(* Sail has no events, and the exported models record none. A statement
   about a form whose s2n-bignum relation records events, such as a load,
   a store or a branch, compares both relations through
   sail_hl_without_events, which empties the event list of every final
   state: sail_hl_without_events c R s t holds when some final state u of
   R from s equals t once the event component c of both is set to the
   empty list. Every other state component is still compared. *)

let sail_hl_without_events = new_definition
 `sail_hl_without_events (c:(A,B list)component) (R:A->A->bool) s t <=>
    ?u. R s u /\ write c [] u = write c [] t`;;
