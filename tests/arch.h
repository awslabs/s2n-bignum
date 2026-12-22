// On x86 machines, restrict the set of tested functions appropriately
// if the machine does not seem to support the BMI2 and ADX extensions,
// AVX2 or AVX-512.

enum arch_name { ARCH_X86_64, ARCH_AARCH64 };

#ifdef __x86_64__

int cpuid_extendedfeatures(void)
{ int a = 7, b = 0, c = 0, d = 0;
  asm ("cpuid\n\t"
    : "=a" (a), "=b" (b), "=c" (c), "=d" (d)
    : "0" (a), "2" (c));
  return b;
}

int supports_bmi2_and_adx(void)
{ int c = cpuid_extendedfeatures();
  return (c & (1ul<<8)) && (c & (1ul<<19));
}

int cpuid_basicfeatures(void)
{ int a = 1, b = 0, c = 0, d = 0;
  asm ("cpuid\n\t"
    : "=a" (a), "=b" (b), "=c" (c), "=d" (d)
    : "0" (a), "2" (c));
  return c;
}

// AVX2 needs the processor feature (CPUID.(EAX=7,ECX=0):EBX[5]) and the
// operating system to save the YMM state (CPUID.1:ECX.OSXSAVE[27] and
// XCR0 bits 1 and 2). The ML-KEM rejection sampler does not use AVX2 but
// BMI2 (PEXT), with POPCNT and SSE4.1, which every processor with BMI2
// has, so it is gated on supports_bmi2_and_adx instead.

int supports_avx2(void)
{ int c = cpuid_basicfeatures();
  unsigned int xcr0, xcr0_hi;
  if (!(c & (1ul<<27)) || !(c & (1ul<<28))) return 0;
  asm ("xgetbv" : "=a" (xcr0), "=d" (xcr0_hi) : "c" (0));
  if ((xcr0 & 6) != 6) return 0;
  return (cpuid_extendedfeatures() & (1ul<<5)) != 0;
}

// AVX-512F needs the processor feature (CPUID.(EAX=7,ECX=0):EBX[16]) and
// the operating system to save the opmask and ZMM state as well as the YMM
// state (XCR0 bits 1, 2, 5, 6 and 7). AVX-512VL is CPUID.(EAX=7,ECX=0):EBX[31].

int supports_avx512f(void)
{ int c = cpuid_basicfeatures();
  unsigned int xcr0, xcr0_hi;
  if (!(c & (1ul<<27))) return 0;
  asm ("xgetbv" : "=a" (xcr0), "=d" (xcr0_hi) : "c" (0));
  if ((xcr0 & 0xe6) != 0xe6) return 0;
  return ((unsigned int) cpuid_extendedfeatures() & (1u<<16)) != 0;
}

int supports_avx512vl(void)
{ return supports_avx512f() &&
         ((unsigned int) cpuid_extendedfeatures() & (1u<<31)) != 0;
}

enum arch_name get_arch_name()
{ return ARCH_X86_64;
}

int supports_arm_sha3(void)
{ // Not an ARM machine at all
  return 0;
}

int supports_arm_aes(void)
{ // Not an ARM machine at all
  return 0;
}

#else

int supports_bmi2_and_adx(void)
{ // AArch64 does not support BMI2 or ADX extension.
  return 0;
}

int supports_avx2(void)
{ // AArch64 does not support AVX2.
  return 0;
}

int supports_avx512f(void)
{ // AArch64 does not support AVX-512.
  return 0;
}

int supports_avx512vl(void)
{ // AArch64 does not support AVX-512.
  return 0;
}

#if __linux__
  #include <sys/auxv.h>
  #include <asm/hwcap.h>
  int supports_arm_sha3(void)
  {
    long hwcaps = getauxval(AT_HWCAP);
    return (hwcaps & HWCAP_SHA3) != 0;
  }

#elif __FreeBSD__ || __OpenBSD__

  #include <elf.h>
  #include <sys/auxv.h>

  int supports_arm_sha3(void)
  {
    unsigned long hwcaps;
    if (elf_aux_info(AT_HWCAP, &hwcaps, sizeof(hwcaps)) != 0)
     { printf("Warning: Failed to read AT_HWCAP\n");
       return 0;
     }
    return (hwcaps & HWCAP_SHA3) != 0;
  }

#else

  int supports_arm_sha3(void)
  {
  #if __ARM_FEATURE_SHA3
    return 1;
  #else
    return 0;
  #endif
  }

#endif

#if __linux__
  #include <sys/auxv.h>
  #include <asm/hwcap.h>
  int supports_arm_aes(void)
  {
    long hwcaps = getauxval(AT_HWCAP);
    return (hwcaps & HWCAP_AES) != 0;
  }

#elif __FreeBSD__ || __OpenBSD__

  #include <elf.h>
  #include <sys/auxv.h>
  int supports_arm_aes(void)
  {
    unsigned long hwcaps;
    if (elf_aux_info(AT_HWCAP, &hwcaps, sizeof(hwcaps)) != 0)
     { printf("Warning: Failed to read AT_HWCAP\n");
       return 0;
     }
    return (hwcaps & HWCAP_AES) != 0;
  }

#else

  int supports_arm_aes(void)
  {
  #if __ARM_FEATURE_AES
    return 1;
  #else
    return 0;
  #endif
  }

#endif

enum arch_name get_arch_name()
{ return ARCH_AARCH64;
}

#endif
