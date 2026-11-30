Require Import PM.pm.lib.maps.

Require Import String.
Require Import Equivalence.
Require Import Morphisms.

Declare Scope debug_pf.
Declare Scope pf.
Declare Scope debug_mat.
Declare Scope mat.

(* Reference: https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html *)


(* TODO:
  notations
  - [ ] abs & app
  - [ ] matrix
  - [ ] custom language
*)
Module Matrix.
  (* TODO: put below `PropFunc` module when it is finished *)

  Inductive ty : Type :=
  (* Proposition/matrix of more than nth order? *)
  | t_Any : nat -> ty
  | t_Mat : ty -> ty -> ty
  | t_Individual : ty
  | t_Others
  .

  Inductive expr : Type :=
  | e_Individual : string -> expr
  | e_MatAbs : expr -> ty -> expr -> expr
  | e_ImpApp : expr -> expr -> expr
  | e_PredApp : expr -> expr -> expr
  | e_Or : expr -> expr -> expr
  | e_Neg : expr -> expr
  .
  
  (* TODO: examples, maybe more complicated examples for MatApp *)
  (* Example example_id_mat_step :
    step (e_App 
      (e_MatAbs (e_Var "x") (t_Others True) (e_Var "x")) 
      (e_MatAbs (e_Var "y") (t_Others True) (e_Var "y")))
      (e_MatAbs (e_Var "y") (t_Others True) (e_Var "y")).
  Proof.
    apply PM_MatAbs.
  Qed. *)

  (* TODO:
  - design the `shift` for types
  - design the `!` for predicative application
  - note that matrix's type might not be just fun x -> y
  

  *)

  (* TODO: draft for typing

  TODO: mat should have both app and abs concerned in typing
  
  (* Is this rule correct..? *)
  | T_MatVar : forall Gamma s, type Gamma (e_Var s) t_Individual
  (* Is the `t` below correct? *)
  | T_MatVarAbs : forall Gamma s e t,
    type (update Gamma s t_Individual) e t
    -> type Gamma (e_MatAbs (e_Var s) t_Individual e) (t_Mat t_Individual t)
  (* We don't have abstraction rules for matrix???? *)
  (* Order + 1??? *)
  | T_MatMatAbs : forall Gamma s t1 t2 e n m,
    type Gamma (e_Var s) (t_Mat t1 (t_Order n)) (* TODO: "update" *)
    -> type Gamma e (t_Mat t2 (t_Order m)) 
    (* 
    draft:
    (var)f1 : t1 -> ... t4 -> t2
    f2 : t2 -> t3
    f2 f1 : t1 -> ... t4 -> t3

    (var) i1 : Individual "i1" (?)
    (var) i2 : Individual "i2" (?)
    f : Individual -> Individual -> Order 0

    (var) f1 : t1 -> t2
    (var) f2 : t1 -> t2
    f3 : t2 -> t2 -> t3
    f1 f1 f2 : t1(?) -> t3
    *)
    -> type Gamma (e_MatAbs (e_Var s) (t_Func t2 (t_Order n)) e??????) 
      (t_Func (t_Func t1 -> (t_Order n)) (t_Order ((max n m) + 1)))
  
  *)

End Matrix.

Module PropFunc.
  Inductive ty : Type :=
  (* Proposition of exactly nth order *)
  | t_Order : nat -> ty
  (* Basic constructor for function type *)
  | t_Func : ty -> ty -> ty
  (* Stub type for debugging *)
  | t_Others : Type -> ty
  .

  Inductive expr : Type :=
  | e_Var : string -> expr
  | e_Abs : expr -> ty -> expr -> expr
  | e_App : expr -> expr -> expr
  | e_Or : expr -> expr -> expr
  | e_Neg : expr -> expr
  .

  Notation " A '<or>' B " := (e_Or A B)
    (at level 80, B at level 200, right associativity,
    format "'[ ' A '/' '[ ' <or> ']' '/' B ']'")
    : debug_pf.

  Notation " '<neg>' A" := (e_Neg A)
    (at level 75, A at level 200, right associativity)
    : debug_pf.

  (* TODO: fine a notation easier to use *)
  Notation " '<|' s '|>' " := (e_Var s)
    (at level 85, s at level 200, right associativity)
    : debug_pf.

  Open Scope debug_pf.

  Inductive value : expr -> Prop :=
  | v_var : forall s, value (<| s |>)
  | v_abs : forall x T e1,
      value (e_Abs x T e1)
  .

  
  (* Only substitute when e1 is an individual *)
  (* 
  - e1: the expression
  - p: the exact individual to be substed
  - e2: the expression to be substed into
  
  TODO: rewrite as inductive rules
  *)
  
  Fixpoint subst (e1 p e2 : expr) : expr :=
    match p with 
    | e_Var s =>
      match e1 with 
      | <| s' |> => if String.eqb s s' then e2 else e1
      | e_Abs e1' T e2' => e_Abs (subst e1' p e2) T (subst e2' p e2)
      | e_App e1' e2' => e_App (subst e1' p e2) (subst e2' p e2)
      | e1' <or> e2' => (subst e1' p e2) <or> (subst e2' p e2)
      | <neg> e1' => <neg> (subst e1' p e2)
      end
    | _ => e1
    end.

  Example example_subst_1 :=
    subst (<|"q"|> <or> <|"p"|>)
      (<|"p"|>)
      (<|"r"|> <or> <|"s"|>).
  Compute example_subst_1.

  Example example_subst_2 :=
    subst (e_Abs (<|"p"|>) (t_Others True) (<|"p"|> <or> <|"q"|>))
      (<|"q"|>)
      (<|"r"|> <or> <|"s"|>).
  Compute example_subst_2.

  Inductive step : expr -> expr -> Prop :=
  | s_Abs : forall p T e v,
      value v
      -> step (e_App (e_Abs p T e) v) (subst e p v)
  (* | PM_MatAbs : forall p1 T e1 p2 e2,
      step (e_App (e_MatAbs p1 T e1) (e_MatAbs p2 T e2))
      (e_MatAbs p2 T (subst e1 p1 e2)) *)
  | s_App1 : forall e1 e1' e2,
      step e1 e1'
      -> step (e_App e1 e2) (e_App e1' e2)  
  | s_App2 : forall v e2 e2',
      value v 
      -> step e2 e2'
      -> step (e_App v e2) (e_App v e2')
  .

  Example example_id_func_step :
    step (e_App (e_Abs (<|"x"|>) (t_Others True) (<|"x"|>)) (<|"y"|>)) (<|"y"|>).
  Proof.
    apply s_Abs.
    apply v_var.
  Qed.

  Definition context := partial_map ty.

  Inductive type : context -> expr -> ty -> Prop :=
    (* TODO: 
    - shall we have `update` into something else, if we are doing forward reasoning?
    *)
  | T_Abs : forall Gamma s t e1 t1,
    type (update Gamma s t) e1 t1
    -> type Gamma (e_Abs (<|s|>) t e1) (t_Func t t1)
  | T_App : forall Gamma e1 t1 e2 t2,
    type Gamma e1 (t_Func t1 t2)
    -> type Gamma e2 t1
    -> type Gamma (e_App e1 e2) t2
  .

  Close Scope debug_pf.
End PropFunc.


(* Notation "x '⊢>' v ';' m " := (update m x v)
  (in custom stlc_tm at level 0, x constr at level 0, v custom stlc_ty, right associativity) : stlc_scope. *)
(* Notation "x '⊢>' v " := (update empty x v)
  (in custom stlc_tm at level 0, x constr at level 0, v custom stlc_ty) : stlc_scope. *)
(* Notation "'empty'" := empty (in custom stlc_tm) : stlc_scope. *)

Definition eqv (e1 e2 : expr) : Prop := denote e1 = denote e2.

(* Instance eqv_Equiv : Equivalence eqv.
Proof.
  split.
  (* Reflexivity *)
  {
    unfold Reflexive.
    intro e. 
    unfold eqv.
    reflexivity.
  }
  (* Symmetricity *)
  {
    intros e1 e2 H.
    unfold eqv in *.
    symmetry.
    assumption.
  }
  (* Transitivity *)
  {
    intros e1 e2 e3 H1 H2.
    unfold eqv in *.
    transitivity (denote e2).
    assumption. 
    assumption.
  }
Qed.

Instance Lit_proper : Proper (eq ==> eqv) Lit.
Proof. 
  unfold Proper.
  unfold "==>".
  intros n m H.
  unfold eqv.
  simpl. 
  rewrite H. 
  reflexivity. 
Qed.

Instance Add_proper : Proper (eqv ==> eqv ==> eqv) Add.
Proof.
  intros a a' Ha b b' Hb; unfold eqv in *; simpl.
  rewrite Ha, Hb.
  reflexivity.
Qed.
(* 
Lemma add_0_l : forall e, eqv (Add (Lit 0) e) e.
Proof. 
  intro e.
  unfold eqv.
  simpl.
  (* destruct e. *)
  reflexivity.
Qed. *)

Goal forall a b, eqv (Add (Add (Lit 0) a) b) (Add a b).
Proof. 
  intros a b. 
  rewrite add_0_l. 
  reflexivity. 
Qed.

Goal forall a b, eqv (Add (Add (Lit 0) a) (Add (Lit 0) b)) (Add a b).
Proof. 
  intros a b. 
  rewrite add_0_l. 
  reflexivity. 
Qed.

Goal forall a b, eqv (Add (Add (Lit 0) a) (Add (Lit 0) b))
                    (Add a (Add (Lit 0) b)).
Proof. intros a b. rewrite add_0_l at 1. reflexivity. Qed. *)

(* 
NOTE:
1. It seems that we have to customize the order to type the expressions and design the 
typing for it
2. https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html
3. https://www.cs.cornell.edu/courses/cs6115/2024fa/lectures/lec26_setoid_rewrite.html TODO: delete?
4. https://www.cis.upenn.edu/~plclub/blog/2020-05-15-Rewriting-in-Coq/

TODO:
1. immediately translate definitions in chapter 1 and see if 
literal props also work out
2. Design the function form correctly
3. Should I also design an extra syntax to just produce the typed version?

Function should be able to
- Apply to parameters
- Be abstracted away from a proposition
- Be turned into a quantified prop
- Have its own specific type
- Deal with situation when it is untyped - when should it be untyped?

Future: 
1. reorganize the notation with `Reserved Notation`. This also helps eliminating redundant notations in ch9 & 10
2. Distinguish between def equality and prop equality
*)

(* TODO: in the future, to be more polymorphic, we might want to substitute the `Order n` into something more general... *)
Definition is_eprop {n : nat} (p : Order n) : Prop. Admitted.
(* UNUSED *)
Definition is_func {n : nat} (p : Order n) : Prop. Admitted.
(* TODO: define notation for eq_order *)
Definition eq_order {n m : nat} (on : Order n) (om : Order m) : Prop. Admitted.

Open Scope debug_pm_ops.

Notation " A '<and>' B " := (Exp.And A B)
  (at level 80, B at level 200, right associativity,
  format "'[ ' A '/' '[ ' <and> ']' '/' B ']'")
  : debug_pm_ops.
Example example_debug_and_1 (X Y : Exp.t) := X <and> Y.

Example example_or_1 (X Y : Exp.t) := Exp.Or X Y.
Example example_or_2 (X Y Z : Exp.t) := Exp.Or X (Exp.Or Y Z).



(* TODO:
- to be updated with test_type_asserted 
- to be put into an inductive type
- abbreviate `Order 0` when possible
- context support and abbreviation for context 
*)
Definition PM_asserted (X : Exp.t) (T : Type) : Prop. Admitted.
Example example_asserted_1 (X : Exp.t) := PM_asserted X (Order 1).

Notation " '<|->' A :: T " := (PM_asserted A T)
  (at level 80, A at level 9, T at level 200, left associativity)
  : debug_pm_ops.
Example example_debug_asserted_1 (X : Exp.t) := <|-> X :: Order 0.
Example example_debug_asserted_2 (X Y Z : Exp.t) :=
  <|-> ((X <and> (Y <and> Z)) <imp> (X <and> Y)) :: Order 0.
(* We can distinguish between PM impl and normal Rocq impl *)
Example example_debug_asserted_3 {n : nat} (X Y : Exp.t) :=
  (<|-> (X <imp> Y) :: Order 0) -> (<|-> X :: Order 0) -> (<|-> Y :: Order 0).

(* 
(* *1.7 *)
Definition test_n1_7 {n : nat} (P : Order n) : 
  is_eprop P -> is_eprop (<neg> P).
Admitted.

(* *1.71 *)
Definition test_n1_71 {n : nat} (P Q : Order n) :
  is_eprop P -> is_eprop Q -> is_eprop (P <and> Q).
Admitted.

(* TODO: design the form for function before expressing this *)
(* *1.72 *)
Definition test_n1_72 {n : nat} (Phi Psi : Order n) : Prop.
Admitted. *)

Close Scope debug_pm_ops.

Open Scope pm_ops.
Close Scope pm_ops.

(* UNUSED. TODO:
- Should we only shift asserted propositions or directly on propositions? 
- Should we design as a tactic or a function?
*)
Definition shift : Prop. Admitted.

(* DRAFT: design the correct form for function. Currently what in mind:
f := (^x y z, ...) with a strict algo to eval into a proposition, or abstract
from a proposition

Lemma __placeholder_prop : Prop.
Admitted.

Ltac saturate_prop_args t :=
  let ty := type of t in
  lazymatch ty with
  | Prop -> ?rest =>
      let t' := constr:(t __placeholder_prop) in
      saturate_prop_args t'
  | _ => t
  end.
*)

(* **************** *)

(* TODO: add more things to context 
- context should somewhat express the maximum proposition order
- context should also somewhat express the base order
- implement a init for context
- recheck `empty` for context
*)
Definition context (A : Type) := partial_map A.

Definition test_type_asserted {A : Type} (gamma : context A) (P : Exp.t) (type : Type) 
  : Prop.
Admitted.
Example test_type_asserted_1 (A : Type) := forall (gamma : context A) (P : Exp.t) 
  (ord : nat),
  test_type_asserted gamma P (Order ord) -> test_type_asserted gamma P (Order ord).

Open Scope debug_pm_ops.

Axiom neg_intro : forall (A : Type) (c : context A) (n : nat) (P : Exp.t),
  test_type_asserted c P (Order n)
  -> test_type_asserted c (<neg> P) (Order n).

(* NOTE:
\/ should have a type of (Order x, Order y) -> Order (max x y); 2 ways to understand \/:
1. bottom-up: if subterms are typed, \/ can be typed
2. top-down: if the whole proposition is of type x, \/ should be of type y
*)
(* Axiom or_intro : forall (A : Type) (c : context A) (n m : nat) (P Q : Exp),
  test_type_asserted c P (Order n)
  -> test_type_asserted c Q (Order m)
  -> test_type_asserted c (P <or> Q) (Order (max n m)).

Axiom and_intro : forall (A : Type) (c : context A) (n m : nat) (P Q : Exp),
  test_type_asserted c P (Order n)
  -> test_type_asserted c Q (Order m)
  -> test_type_asserted c (P <and> Q) (Order (max n m)). *)

Axiom binop_intro : forall {A : Type} (n m : nat) (c : context A) (P Q : Exp.t)
  (op : Exp.t -> Exp.t -> Exp.t),
  test_type_asserted c P (Order n)
  -> test_type_asserted c Q (Order m)
  -> test_type_asserted c (op P Q) (Order (max n m)).

Definition or_intro {A : Type} (n m : nat) (c : context A) (P Q : Exp.t)
  := binop_intro n m c P Q (Exp.Or).

Definition and_intro {A : Type} (n m : nat) (c : context A) (P Q : Exp.t)
  := binop_intro n m c P Q (Exp.And).

Axiom individual_intro : forall {A : Type} (c : context A) (P : Exp.t),
  (* TODO:
  - specify that context has base order
  - state that individual has the base order
  *)
  test_type_asserted c P (Order 0).

(* TODO: design a rule to work when we need to subst for a theorem *)
(* Axiom subst_thm : forall {A : Type} (c : context A) (thm : Prop)
(P : Exp), *)

(* 
TODO:
- a special type `PM_Prop` := Prop, but is of a instance of typeclass `Thm`
typeclass `Thm` allows to extract something..?
- maybe we need to design a rule `(type -> type) -> (prop -> prop)` to support
making `assert type` into a prop, or stick with how sf plf makes it 
*)
Definition subst_thm {A : Type} (c : context A) (thm : Prop) : Type.
Admitted.
  (* ... match thm with *)



(*
TODO: 
- redesign type_asserted into typed + asserted, checking type before asserting them
- figure out a way to pass in the context
- when passing in the individuals, should we add them into the context?
*)

(* TODO: demonstrate 2.01 *)
Theorem test_n2_01 {c : context Exp.t} (P : Exp.t) :
  test_type_asserted c
    ((P <imp> (<neg> P)) <imp> (<neg> P))
    (Order 0).
Proof.
  (* TODO:
  3. use the individuals to construct everything above
  4. how about filling in parameters for functions..?
  *)
  (* NOTE: temp way to properly introduce P with order 0, but how about 
    other things?... *)
  pose proof (individual_intro c P) as tP.
  assert (S1 : test_type_asserted c
    ((<neg> P) <or> (<neg> P) <imp> (<neg> P))
    (Order 0)).
  {
    admit.
  }
Admitted.

Close Scope debug_pm_ops.
