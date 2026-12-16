#!/bin/bash
# Check that the HOL Light object reader (common/elf.ml) reads Mach-O objects
# the same way as ELF objects, for every source with a read-only table.
#
#   tools/check-macho-import.sh [HOLDIR]      (run from the repository root)
#
# The proofs check the object files of the build: ELF on Linux, Mach-O on
# macOS. For each library source with a read-only table (the objects whose
# proofs import read-only data and relocations; the tutorial and proofs
# trees are left out, as in the Mach-O CI job), this builds the ELF object
# as the Linux build does and a Mach-O object with clang's Apple targets,
# as the macOS Makefiles do, and compares what load_elf_x86 / load_elf_arm
# read from the two: the code bytes, the read-only constants and the
# relocations. The ARM proofs map the Mach-O names of their table (with a
# leading underscore, or the section-start symbol ltmp1) to the same
# constant as the ELF names, so ARM names are compared after the same
# mapping.
#
# Needs clang with the x86_64-apple-macos and arm64-apple-macos targets, the
# ELF assemblers that the x86 and arm Makefiles use, and HOL Light in HOLDIR
# (default $HOME/hol-light). Run it on Linux, where the Makefiles build ELF
# objects: on macOS they build Mach-O, so the check would compare the Mach-O
# reader with itself, and it fails there instead.

set -e
holdir=${1:-${HOLDIR:-$HOME/hol-light}}
root=$(CDPATH= cd "$(dirname "$0")/.." > /dev/null && pwd)
cd "$root"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Assemble SRC as Mach-O for ARCH (x86 or arm), as the macOS Makefiles do.
macho() {
  local arch=$1 src=$2 out=$3 win=$4
  if [ "$arch" = x86 ]; then
    sed -e 's/\/\/.*//' "$src" |
      clang -target x86_64-apple-macos11 -E -I include -DWINDOWS_ABI=$win \
        -xassembler-with-cpp - | tr ';' '\n' |
      clang -target x86_64-apple-macos11 -c -x assembler - -o "$out"
  else
    sed -e 's/\/\/.*//' "$src" |
      clang -target arm64-apple-macos11 -E -I include -xassembler-with-cpp - |
      tr ';' '\n' |
      clang -target arm64-apple-macos11 -march=armv8.2-a+sha3 -c \
        -x assembler - -o "$out"
  fi
}

driver=$tmp/driver.ml
cat > "$driver" <<'EOF'
needs "x86/proofs/base.ml";;
let macho_failures = ref 0;;
let macho_report ok what file =
  if ok then Printf.printf "MACHO-IMPORT OK %s\n%!" file else
  (macho_failures := !macho_failures + 1;
   Printf.printf "MACHO-IMPORT FAIL %s: %s differ\n%!" file what);;
let macho_compare load norm elf mo =
  try
    if not (is_elf_file elf) then
      failwith (elf ^ " is not an ELF object (run on Linux)");
    let t1,c1,r1 = load (load_file elf) and t2,c2,r2 = load (load_file mo) in
    let names = map fst (c1 @ c2) in
    (* The constants are compared as sets: ELF lists them in symbol-table
       order, Mach-O in address order, and the proofs bind them by name. *)
    let nc c = sort (<) (map (fun (n,b) -> norm names n,Bytes.to_string b) c)
    and nr = map (fun (ty,(off,nm,ad)) -> ty,(off,norm names nm,ad)) in
    let show_c c = String.concat ", " (map (fun (n,b) ->
      n ^ "/" ^ string_of_int (Bytes.length b)) c)
    and show_r r = String.concat ", " (map (fun (_,(off,nm,ad)) ->
      Printf.sprintf "0x%x:%s:%d" off nm ad) r) in
    let diffs =
      (if t1 = t2 then [] else ["code bytes"]) @
      (if nc c1 = nc c2 then [] else ["read-only constants"]) @
      (if nr r1 = nr r2 then [] else ["relocations"]) in
    macho_report (diffs = []) (String.concat ", " diffs) mo;
    if diffs <> [] then
      Printf.printf
        ("  ELF:    code %d bytes, constants [%s], relocations [%s]\n" ^^
         "  Mach-O: code %d bytes, constants [%s], relocations [%s]\n%!")
        (Bytes.length t1) (show_c c1) (show_r r1)
        (Bytes.length t2) (show_c c2) (show_r r2)
  with Failure s ->
    (macho_failures := !macho_failures + 1;
     Printf.printf "MACHO-IMPORT FAIL %s: %s\n%!" mo s);;
let macho_norm_x86 _ s = s;;
let macho_norm_arm names s =
  let strip s = if String.length s > 0 && s.[0] = '_'
                then String.sub s 1 (String.length s - 1) else s in
  if s = "WHOLE_READONLY" || s = "ltmp1" ||
     mem (strip s) (map strip names) then "TABLE" else s;;
let macho_x86 = macho_compare load_elf_x86 macho_norm_x86;;
let macho_arm = macho_compare load_elf_arm macho_norm_arm;;
EOF

for src in $(grep -l const_data x86/*/*.S | grep -v "^x86/\(tutorial\|proofs\)/" | sort); do
  obj=${src#x86/}; obj=${obj%.S}
  make -s -C x86 "$obj.o" "$obj.obj" > /dev/null
  base=$(echo "$obj" | tr / _)
  macho x86 "$src" "$tmp/$base.o" 0
  macho x86 "$src" "$tmp/$base.obj" 1
  echo "macho_x86 \"x86/$obj.o\" \"$tmp/$base.o\";;" >> "$driver"
  echo "macho_x86 \"x86/$obj.obj\" \"$tmp/$base.obj\";;" >> "$driver"
done
for src in $(grep -l const_data arm/*/*.S | grep -v "^arm/\(tutorial\|proofs\)/" | sort); do
  obj=${src#arm/}; obj=${obj%.S}
  make -s -C arm "$obj.o" > /dev/null
  base=arm_$(echo "$obj" | tr / _)
  macho arm "$src" "$tmp/$base.o"
  echo "macho_arm \"arm/$obj.o\" \"$tmp/$base.o\";;" >> "$driver"
done
echo 'Printf.printf "MACHO-IMPORT %d failure(s)\n%!" !macho_failures;;' \
  >> "$driver"

# A plain toplevel reading the driver (no line editor)
LINE_EDITOR=env "$holdir/hol.sh" < "$driver" > "$tmp/log" 2>&1 || true
grep -o "MACHO-IMPORT.*\|  ELF: .*\|  Mach-O: .*" "$tmp/log" || { tail -20 "$tmp/log"; exit 1; }
grep -q "MACHO-IMPORT 0 failure(s)" "$tmp/log"
