module Bug5239

(* There is no subtyping on the domains of arrows. Shrinking the domain of a
   function forgets its results on the rest of the domain. When that was the
   identity, the function could still be recovered, which embeds every
   [c:Type0] into a single type of functions and contradicts Cantor's theorem. *)

open FStar.FunctionalExtensionality

#set-options "--warn_error -288" // has_type

(* A function is not in the arrow types with a smaller domain... *)

[@@expect_failure [19]]
let smaller_tot (f:int -> int) = assert (has_type f (nat -> int))

[@@expect_failure [19]]
let smaller_gtot (f:int -> GTot int) = assert (has_type f (nat -> GTot int))

[@@expect_failure [19]]
let smaller_second (f:int -> int -> int) = assert (has_type f (int -> nat -> int))

(* ... but can be used there: it is eta-expanded. *)
let restrict (f:int -> int) : (nat -> int) = f

let restrict_eq (f:int -> int) = assert ((f <: (nat -> int)) == (fun (x:nat) -> f x))

let restrict_arg (f:int -> int) (l:list nat) : list int = List.Tot.map f l

let restrict_contravariant (f:(nat -> int) -> int) : ((int -> int) -> int) = f

let restrict_dv (f:int -> Dv int) : (nat -> Dv int) = f

let restrict_dependent (f:(x:int -> y:int -> z:int{z = x+y}))
  : (x:nat -> y:nat -> z:nat{z = x+y}) = f

(* Codomains are still covariant, without a coercion. *)
let codomain (f:int -> nat) = assert (has_type f (int -> int))

(* The domains only need to be provably equal. *)
let equal_domains (#n:nat) (f:(i:nat{i < n} -> int)) (m:nat{m == n}) =
  assert (has_type f (i:nat{i < m} -> int))

(* In its own body, a recursive function is only defined on the smaller
   arguments, so it is not the function that the definition is known as
   outside: the equation of [f] must not identify the two. *)
let is_own_restriction (x:nat) (h:(y:nat{y < x} -> prop)) : prop =
  h == (fun (y:nat{y < x}) -> h y)
let holds (x:nat) (h:(y:nat{y < x} -> prop)) : (b:prop{b}) =
  assert (is_own_restriction x h); is_own_restriction x h
let rec f (x:nat) : (b:prop{b}) = match x with | 0 -> True | _ -> holds x f

[@@expect_failure [19]]
let f_is_own_restriction () =
  assert (f 3);
  norm_spec [zeta; delta_only [`%f; `%holds; `%is_own_restriction]; iota; primops] (f 3);
  assert (has_type f (y:nat{y < 3} -> prop))

let d : Type0 = x:unit{False} -> Tot int

(* The expansion [fun x -> f x] is well-typed, as it is never called. *)
let cast (#c: Type0) (f: unit -> Tot c) : d = f

[@@expect_failure [19]]
let cast_inj (#c: Type0) (f g: unit -> Tot c)
  : Lemma (requires cast f == cast g) (ensures f () == g ()) = ()

(* In fact, [d] has only one element. *)
let d_unique (f g:d) : Lemma (f == g) = extensionality _ _ f g

(* The codomain can also be rewritten first, so that only the domain changes. *)
let e : Type0 = x:unit{False}
let arr (k: e -> Type0) : Type0 = x:e -> Tot (k x)
let konst (c: Type0) : (e -> Type0) = fun _ -> c

let d_eq (c: Type0) : Lemma (arr (konst int) == arr (konst c)) =
  extensionality e (fun _ -> Type0) (konst c) (konst int)

let coerce (#a #b: Type0) (_: squash (a == b)) (x: a) : y:b{y === x} = coerce_eq #a #b () x

let restrict_e (#c: Type0) (f: unit -> Tot c) : arr (konst c) = fun x -> f x
let cast' (#c: Type0) (f: unit -> Tot c) : arr (konst int) =
  d_eq c; coerce () (restrict_e f)

[@@expect_failure [19]]
let restrict_is_identity (#c: Type0) (f: unit -> Tot c) = assert (has_type f (arr (konst c)))

[@@expect_failure [19]]
let cast_inj' (#c: Type0) (f g: unit -> Tot c)
  : Lemma (requires cast' f == cast' g) (ensures f () == g ()) =
  d_eq c;
  assert (restrict_e f === cast' f);
  assert (restrict_e g === cast' g);
  assert (restrict_e f == restrict_e g)

(* The smaller domain need not be empty either. *)
let t : Type0 = b:bool{b == true}
let fam (c: Type0) (b: bool) : Type0 = if b then unit else c
let restrict_t (#c: Type0) (f: (b:bool -> Tot (fam c b))) : (x:t -> Tot (fam c x)) = f

[@@expect_failure [19]]
let restrict_t_inj (#c: Type0) (f g: (b:bool -> Tot (fam c b)))
  : Lemma (requires restrict_t f == restrict_t g) (ensures f false == g false) = ()

(* The SMT encoding has an axiom [l = g] for a lambda [l] of the form
   [fun x -> g x]. Here [g] is not a function: it is [3] if [b] is false. So the
   axiom must require that [g] has the type of [l]. *)
let coerce_eq (#a #b:Type0) (x:a) (_:squash (a == b)) : b = x
let use_neg (f:(x:int{x < 0}) -> int) : bool = true
let use_nat (f:nat -> int) : bool = true
let mention (b:bool) : prop = True

[@@expect_failure [19]]
let eta_ill_typed (b:bool{b == false}) : Lemma (has_type 3 (int -> int)) =
  let r =
    b && use_neg (fun (x:int{x < 0}) -> (if b then (fun (x:int{x < 0}) -> x) else coerce_eq 3 ()) x)
      && use_nat (fun (x:nat) -> (if b then (fun (x:nat) -> x) else coerce_eq 3 ()) x) in
  assert (mention r)
