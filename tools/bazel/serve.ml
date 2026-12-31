(* Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
   SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0 *)

(* A long-lived variant of tools/proof_batch/worker.ml for Bazel's
   persistent workers. Hol_lib and Proof_base have finished initializing
   when this runs. It reads one request per line on stdin,
     <id> TAB <artifact> TAB <log> TAB <directory>
   forks a child that changes to <directory>, redirects its output to <log>
   and runs the plugin or executable, and prints
     done TAB <id> TAB <status> TAB <seconds>
   on stdout when the child ends. No proof runs in this process. *)

let flush_output () =
  Format.pp_print_flush Format.std_formatter ();
  Format.pp_print_flush Format.err_formatter ();
  flush stdout;
  flush stderr

let run_child artifact log dir =
  Unix.chdir dir;
  let fd = Unix.openfile log [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL] 0o600 in
  Unix.dup2 fd Unix.stdout;
  Unix.dup2 fd Unix.stderr;
  Unix.close fd;
  if Filename.check_suffix artifact ".native" then
    Unix.execv artifact [|artifact|]
  else
    try
      Dynlink.loadfile_private artifact;
      flush_output ();
      print_endline "Proof batch plugin returned";
      exit 0
    with exn ->
      Printf.eprintf "Exception: %s\n%!" (Printexc.to_string exn);
      exit 1

let describe = function
  | Unix.WEXITED 0 -> "ok"
  | Unix.WEXITED n -> Printf.sprintf "exit %d" n
  | Unix.WSIGNALED n -> Printf.sprintf "signal %d" n
  | Unix.WSTOPPED n -> Printf.sprintf "stopped %d" n

let active : (int, string * float) Hashtbl.t = Hashtbl.create 16

let rec reap () =
  match Unix.waitpid [Unix.WNOHANG] (-1) with
  | 0, _ -> ()
  | pid, status ->
      (match Hashtbl.find_opt active pid with
       | Some (id, start) ->
           Hashtbl.remove active pid;
           Printf.printf "done\t%s\t%s\t%.3f\n%!" id (describe status) (Unix.gettimeofday () -. start)
       | None -> ());
      reap ()
  | exception Unix.Unix_error (Unix.ECHILD, _, _) -> ()
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> reap ()

let start request =
  match String.split_on_char '\t' request with
  | [id; artifact; log; dir] ->
      (match Unix.fork () with
       | 0 ->
           (try run_child artifact log dir with exn ->
              Printf.eprintf "%s: %s\n%!" artifact (Printexc.to_string exn);
              Unix._exit 1)
       | pid -> Hashtbl.add active pid (id, Unix.gettimeofday ()))
  | _ -> Printf.printf "done\t?\tbad request %S\t0\n%!" request

let () =
  Printf.printf "ready\t%.3f\n%!" (Unix.gettimeofday ());
  flush_output ();
  let buffer = Buffer.create 4096 and chunk = Bytes.create 4096 in
  let rec loop () =
    let ready, _, _ =
      try Unix.select [Unix.stdin] [] [] 0.05
      with Unix.Unix_error (Unix.EINTR, _, _) -> [], [], [] in
    reap ();
    if ready = [] then loop ()
    else begin
      let n = Unix.read Unix.stdin chunk 0 (Bytes.length chunk) in
      if n = 0 then begin
        (* Bazel closed the pipe: let running proofs finish, then exit. *)
        while Hashtbl.length active > 0 do Unix.sleepf 0.05; reap () done;
        exit 0
      end;
      Buffer.add_subbytes buffer chunk 0 n;
      let text = Buffer.contents buffer in
      let lines = String.split_on_char '\n' text in
      let rec go = function
        | [last] -> Buffer.clear buffer; Buffer.add_string buffer last
        | line :: rest -> if line <> "" then start line; go rest
        | [] -> () in
      go lines;
      loop ()
    end in
  loop ()
