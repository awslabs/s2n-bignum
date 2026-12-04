(* Deterministic choices about Sail numeric constraints.

   This is deliberately incomplete: fixed arithmetic, affine cancellation,
   explicit assumptions and interval bounds decide which translation to try.
   An unrecognized proposition is not established. No solver answer enters
   this calculation. The caller may ask Sail's solver to validate an already
   selected fact, but failure must abort export, not select another output. *)
open Libsail
open Ast
open Ast_util
open Ast_compare

module Z = Nat_big_num
let zero = Z.zero
let one = Z.of_int 1
let neg_one = Z.of_int (-1)

type interval = Z.num option * Z.num option
let unknown = None, None
let exact n = Some n, Some n
let add (al, ah) (bl, bh) =
  let both f a b = match a, b with
    | Some a, Some b -> Some (f a b) | _ -> None in
  both Z.add al bl, both Z.add ah bh
let scale n (low, high) =
  if Z.equal n zero then exact zero else
  let multiply = Option.map (Z.mul n) in
  if Z.greater_equal n zero then multiply low, multiply high
  else multiply high, multiply low
let smaller a b = if Z.less_equal a b then a else b
let larger a b = if Z.greater_equal a b then a else b
let tighten (al, ah) (bl, bh) =
  let bound f a b = match a, b with
    | Some a, Some b -> Some (f a b)
    | Some n, None | None, Some n -> Some n
    | None, None -> None in
  bound larger al bl, bound smaller ah bh

(* The atoms retain the complete source expression, not just its printed
   variable name. Nexp.compare ignores source locations. *)
type affine = Z.num * Z.num NexpMap.t
let plus (ac, at) (bc, bt) =
  ac |> Z.add bc,
  NexpMap.union (fun _ a b ->
    let n = Z.add a b in if Z.equal n zero then None else Some n) at bt
let times n (c, terms) =
  Z.mul n c, NexpMap.filter_map (fun _ coefficient ->
    let coefficient = Z.mul n coefficient in
    if Z.equal coefficient zero then None else Some coefficient) terms
let rec affine expression =
  let expression = nexp_simp expression in
  let Nexp_aux (aux, _) = expression in
  match aux with
  | Nexp_constant n -> n, NexpMap.empty
  | Nexp_sum (a, b) -> plus (affine a) (affine b)
  | Nexp_minus (a, b) -> plus (affine a) (times neg_one (affine b))
  | Nexp_neg a -> times neg_one (affine a)
  | Nexp_times (a, b) ->
      let ac, at = affine a and bc, bt = affine b in
      if NexpMap.is_empty at then times ac (bc, bt)
      else if NexpMap.is_empty bt then times bc (ac, at)
      else zero, NexpMap.singleton expression one
  | _ -> zero, NexpMap.singleton expression one
let difference a b = plus (affine a) (times neg_one (affine b))
let same_affine (a, at) (b, bt) =
  Z.equal a b && NexpMap.equal Z.equal at bt

let rec negate (NC_aux (aux, _) as proposition) = match aux with
  | NC_true -> nc_false | NC_false -> nc_true
  | NC_le (a,b) -> nc_gt a b | NC_lt (a,b) -> nc_gteq a b
  | NC_ge (a,b) -> nc_lt a b | NC_gt (a,b) -> nc_lteq a b
  | NC_equal (a,b) -> mk_nc (NC_not_equal (a,b))
  | NC_not_equal (a,b) -> mk_nc (NC_equal (a,b))
  | NC_and (a,b) -> nc_or (negate a) (negate b)
  | NC_or (a,b) -> nc_and (negate a) (negate b)
  | NC_app (id, [A_aux (A_bool p, _)]) when string_of_id id = "not" -> p
  | _ -> nc_not proposition

let rec normalize proposition =
  let proposition = constraint_simp proposition in
  let NC_aux (aux, _) = proposition in
  match aux with
  | NC_and (a,b) -> nc_and (normalize a) (normalize b)
  | NC_or (a,b) -> nc_or (normalize a) (normalize b)
  | NC_app (id, [A_aux (A_bool p, _)]) when string_of_id id = "not" ->
      let negated = negate p in
      if NC.compare negated proposition = 0 then proposition
      else normalize negated
  | _ -> proposition

(* All inequalities are integer affine expressions <= 0. Strict bounds
   therefore add one. Equality contributes the two opposite inequalities. *)
let inequalities (NC_aux (aux, _)) = match aux with
  | NC_le (a,b) -> [difference a b]
  | NC_lt (a,b) -> [plus (difference a b) (one, NexpMap.empty)]
  | NC_ge (a,b) -> [difference b a]
  | NC_gt (a,b) -> [plus (difference b a) (one, NexpMap.empty)]
  | NC_equal (A_aux (A_nexp a,_), A_aux (A_nexp b,_)) ->
      [difference a b; difference b a]
  | _ -> []

let analyze assumptions =
  let assumptions = List.concat_map
    (fun p -> constraint_conj (normalize p)) assumptions in
  let bounds = ref NexpMap.empty in
  let fixed = ref KBindings.empty in
  let substitute_constraint proposition =
    KBindings.fold constraint_subst !fixed proposition in
  let substitute_expression expression =
    KBindings.fold nexp_subst !fixed expression in
  let constraints () =
    List.concat_map (fun p -> inequalities (substitute_constraint p)) assumptions in
  let rec interval depth expression =
    if depth = 0 then unknown else
    let c, terms = affine (substitute_expression expression) in
    NexpMap.fold (fun expression coefficient result ->
      add result (scale coefficient (atom (depth - 1) expression))
    ) terms (exact c)
  and atom depth (Nexp_aux (aux, _) as expression) =
    let established = Option.value
      (NexpMap.find_opt expression !bounds) ~default:unknown in
    let calculated = if depth = 0 then unknown else match aux with
      | Nexp_times (a,b) ->
          let al, ah = interval depth a and bl, bh = interval depth b in
          (match al, ah, bl, bh with
           | Some al, Some ah, Some bl, Some bh ->
               let values = [Z.mul al bl; Z.mul al bh; Z.mul ah bl; Z.mul ah bh] in
               Some (List.fold_left smaller (List.hd values) values),
               Some (List.fold_left larger (List.hd values) values)
           | Some al, _, Some bl, _ when Z.greater_equal al zero &&
                 Z.greater_equal bl zero -> Some (Z.mul al bl), None
           | _ -> unknown)
      | Nexp_exp exponent ->
          (match interval depth exponent with
           | Some low, Some high when Z.greater_equal low zero &&
                 Z.less_equal high (Z.of_int 4096) ->
               Some (Z.pow_int (Z.of_int 2) (Z.to_int low)),
               Some (Z.pow_int (Z.of_int 2) (Z.to_int high))
           | Some low, _ when Z.greater_equal low zero -> Some one, None
           | _ -> unknown)
      | Nexp_app (id, [a;b]) when List.mem (string_of_id id) ["div";"mod"] ->
          (match interval depth a, interval depth b with
           | (Some low, Some high), (Some divisor, Some same)
               when Z.equal divisor same && Z.greater divisor zero ->
               if string_of_id id = "div" then
                 Some (Z.div low divisor), Some (Z.div high divisor)
               else Some zero, Some (Z.sub divisor one)
           | _ -> unknown)
      | _ -> unknown in
    tighten established calculated in
  let update expression bound =
    let old = Option.value (NexpMap.find_opt expression !bounds) ~default:unknown in
    let next = tighten old bound in
    if old = next then false
    else begin
      bounds := NexpMap.add expression next !bounds;
      (match expression, next with
       | Nexp_aux (Nexp_var kid, _), (Some low, Some high)
           when Z.equal low high ->
           fixed := KBindings.add kid (arg_nexp (nconstant low)) !fixed
       | _ -> ());
      true
    end in
  List.iter (fun (NC_aux (aux, _)) -> match aux with
    | NC_set (expression, first :: rest) ->
        ignore (update (nexp_simp expression)
          (Some (List.fold_left smaller first rest),
           Some (List.fold_left larger first rest)))
    | _ -> ()) assumptions;
  (* Fixed iteration/depth limits are part of the deterministic policy.
     They affect completeness, never which result a solver happens to find. *)
  let rec propagate fuel =
    if fuel > 0 then begin
      let changed = ref false in
      List.iter (fun (constant, terms) ->
        NexpMap.iter (fun expression coefficient ->
          let remainder = NexpMap.remove expression terms in
          let low, _ = NexpMap.fold (fun atom coefficient result ->
            add result (scale coefficient (interval 8 atom))
          ) remainder (exact constant) in
          Option.iter (fun low ->
            (* coefficient*x + remainder <= 0, using a lower bound for
               remainder. Z.div is Euclidean division; a positive divisor
               therefore gives floor division, including negative inputs. *)
            let bound =
              if Z.greater coefficient zero then
                None, Some (Z.div (Z.negate low) coefficient)
              else if Z.less coefficient zero then
                Some (Z.negate (Z.div (Z.negate low) (Z.negate coefficient))), None
              else unknown in
            if update expression bound then changed := true
          ) low
        ) terms
      ) (constraints ());
      if !changed then propagate (fuel - 1)
    end in
  propagate 8;
  let inconsistent =
    NexpMap.exists (fun _ -> function
      | Some low, Some high -> Z.greater low high | _ -> false) !bounds ||
    List.exists (fun p -> NC.compare p nc_false = 0) assumptions in
  let at_most_zero (c, terms) =
    let _, high = NexpMap.fold (fun expression coefficient result ->
      add result (scale coefficient (interval 8 expression))
    ) terms (exact c) in
    Option.fold ~none:false ~some:(fun n -> Z.less_equal n zero) high in
  let rec known fuel proposition =
    let proposition = normalize (substitute_constraint proposition) in
    let NC_aux (aux, _) = proposition in
    if List.exists (fun assumption ->
          NC.compare (normalize (substitute_constraint assumption)) proposition = 0)
        assumptions then true else
    match aux with
    | NC_true -> true | NC_false -> inconsistent
    | NC_and (a,b) -> known fuel a && known fuel b
    | NC_or (a,b) -> known fuel a || known fuel b
    | NC_app (id, [A_aux (A_bool p, _)])
        when string_of_id id = "not" && fuel > 0 ->
        let negated = negate p in
        if NC.compare negated proposition = 0 then false
        else known (fuel - 1) negated
    | NC_not_equal (A_aux (A_nexp a,_), A_aux (A_nexp b,_)) ->
        known fuel (nc_lt a b) || known fuel (nc_gt a b)
    | _ ->
        let required = inequalities proposition in
        required <> [] && List.for_all (fun goal ->
          at_most_zero goal ||
          List.exists (same_affine goal) (constraints ())) required in
  (fun goal -> inconsistent || known 8 goal),
  (fun expression ->
    if inconsistent then None else
    match interval 8 expression with
    | Some low, Some high when Z.equal low high -> Some low
    | _ -> None)

let proves assumptions goal =
  (* A finite source domain can establish a fact that intervals lose:
     e.g. os in {8,16,32,64} implies os mod 8 = 0. Enumerate only explicit
     domains and alternatives, with a fixed total budget. Never ask the
     solver for values. Follow equalities such as os = width so the domain
     of width is relevant even when only os occurs in the goal. *)
  let rec decide budget assumptions goal =
    if fst (analyze assumptions) goal then true else
    let domains = List.concat_map
      (fun p -> constraint_conj (normalize p)) assumptions in
    let rec connected variables =
      let next = List.fold_left (fun variables proposition ->
        let mentioned = tyvars_of_constraint proposition in
        if KidSet.is_empty (KidSet.inter variables mentioned) then variables
        else KidSet.union variables mentioned) variables domains in
      if KidSet.equal variables next then variables else connected next in
    let variables = connected (tyvars_of_constraint goal) in
    let alternatives = List.find_map (function
      | NC_aux (NC_or (left, right), _) as proposition
          when budget >= 2 && not (KidSet.is_empty
            (KidSet.inter variables (tyvars_of_constraint proposition))) ->
          Some (proposition, left, right)
      | _ -> None) domains in
    match alternatives with
    | Some (proposition, left, right) ->
        let remaining = List.filter (fun p -> NC.compare p proposition <> 0) domains in
        decide (budget / 2) (left :: remaining) goal &&
        decide (budget / 2) (right :: remaining) goal
    | None ->
        let domain = List.find_map (function
          | NC_aux (NC_set (Nexp_aux (Nexp_var kid, _), values), _)
              when KidSet.mem kid variables && values <> [] &&
                   List.length values <= budget -> Some (kid, values)
          | _ -> None) domains in
      match domain with
      | None -> false
      | Some (kid, values) ->
          List.for_all (fun value ->
            let substitute = constraint_subst kid (arg_nexp (nconstant value)) in
            decide (budget / List.length values)
              (List.map substitute assumptions) (substitute goal)) values in
  decide 64 assumptions goal

let constant assumptions expression = snd (analyze assumptions) expression
