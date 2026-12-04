Require Import PM.pm.lib.maps.

Require Export String.
Require Import Equivalence.
Require Import Morphisms.

Declare Scope debug_pf.
Declare Scope pf.
Declare Scope debug_mat.
Declare Scope mat.

(* Reference: 
- https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html
- https://www.cs.cornell.edu/courses/cs6115/2024fa/lectures/lec26_setoid_rewrite.html TODO: delete?
- https://www.cis.upenn.edu/~plclub/blog/2020-05-15-Rewriting-in-Coq/
*)

(* 
TODO: 
- design a `typed` that returns an `either` type
- design functions properly so that they checks type before application

*)

(* TODO:
  notations
  - [ ] funcabs
  - [ ] funcapp
  - [ ] matabs
  - [ ] matapp
  - [ ] matrix : <mat>[| ... |] ( ... )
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

  
  (* UNUSED. TODO:
  - Should we only shift asserted propositions or directly on propositions? 
  - Should we design as a tactic or a function?
  *)
  Definition shift : Prop. Admitted.

End Matrix.

(* TODO: find a better way to use the module in the future *)
(* Module PropFunc. *)
  Inductive ty : Type :=
  (* Proposition of exactly nth order *)
  | t_EProp : ty
  | t_FstProp : ty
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

  Definition context := partial_map ty.

  (* the actual introduction rules for PFs *)
  Inductive type : context -> expr -> ty -> Prop :=
  | T_Var : forall Gamma s, 
    (* Gamma s = Some T -> *)
    type Gamma (<|s|>) t_EProp
  | T_Abs : forall Gamma s t e1 t1,
    type (update Gamma s t) e1 t1
    -> type Gamma (e_Abs (<|s|>) t e1) (t_Func t t1)
  | T_App : forall Gamma e1 t1 e2 t2,
    type Gamma e1 (t_Func t1 t2)
    -> type Gamma e2 t1
    -> type Gamma (e_App e1 e2) t2
  .

  (* TODO: infer type from the rules..? rather than check the types? *)

  Example example_var_typed (s : string) : type empty (<|s|>) t_EProp.
  Proof. apply T_Var. Qed.

  Example example_func_typed : type empty (e_Abs (<|"x"|>) t_EProp (<|"x"|>)) 
    (t_Func t_EProp t_EProp).
  Proof. apply T_Abs. apply T_Var. Qed.

  (* Should we rewrite `step` as elimination rules? *)
  (* Note that step doesn't prevent ill-typed constructions *)
  Inductive step : expr -> expr -> Prop :=
  (* Require typechecking before apply abstraction... is this correct? *)
  | s_Abs : forall p T1 e v,
      value v
      -> step (e_App (e_Abs p T1 e) v) (subst e p v)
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

  (* EXPERIMENT: defining typing by boolean predicate *)
  Definition is_eprop_b (t : ty) : bool :=
    match t with
    | t_EProp => true
    | _ => false
    end.

  Fixpoint is_efunc_b (t : ty) : bool :=
    match t with
    | t_Func t1 t2 => andb (is_eprop_b t1) (is_efunc_b t2)
    | t_EProp => true
    | _ => false
    end.

    
  (* NOTE: Russell's idea on typing *)
  (* TODO: integrate better with the `EProp` and `EFunc` type we have defined *)
  Inductive is_eprop : expr -> Prop :=
  (* By default construction *)
  | eprop_var : forall (s : string), is_eprop (e_Var s)
  (* *1.7 *)
  | eprop_neg : forall (e : expr), 
    is_eprop e
    -> is_eprop (<neg> e)
  (* *1.71 *)
  | eprop_or : forall (e1 e2 : expr),
    is_eprop e1
    -> is_eprop e2
    -> is_eprop (e1 <or> e2)
  .

  (* TODO: neg and or applying on efunc... make conversion *)

  Inductive is_efunc : expr -> Prop :=
  | efunc_neg : forall (e : expr), 
      is_eprop e
      -> is_efunc (e_Abs e t_EProp (<neg> e))
  | efunc_or : forall (e1 e2 : expr),
    is_eprop e1
    -> is_eprop e2
    -> is_efunc (e_Abs e1 t_EProp (e_Abs e2 t_EProp (e1 <or> e2)))
  (* TODO: efunc on neg are efuncs; efunc on or are efuncs *)
  | efunc_neg_func : forall (phi : expr),
      is_efunc phi 
      (* How to add neg in front of phi? *)
      -> is_efunc ????
  
  (* TODO: extend parameters? *)
  (* TODO: more conventions... *)
  (* Axiom is_efunc_fromprop : forall e e1 e2: expr,
    is_eprop e 
    (* unsatifying... nested and multi parameter situation *)
    -> step (e_App e1 e2) = e 
    ->  *)
  (* Axiom is_efunc_func : forall e : expr, 
    if ... is function, combination of ,... are functions *)
  .


  Fixpoint is_efunc (e : expr) : Prop :=
    forall Gamma t1 t2, 
      t1 = t_EProp 
      -> is_efunc
      -> type Gamme e (t_Func e1 e2)

    type Gamma e (t_Func t1 t2).

  Close Scope debug_pf.
(* End PropFunc. *)

(* TODO: design assertion? *)

(* 
DRAFT: instantiate the proper type for rewriting
*)
(* Definition eqv (e1 e2 : expr) : Prop := denote e1 = denote e2. *)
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
TODO
1. reorganize the notation with `Reserved Notation`. This also helps eliminating redundant notations in ch9 & 10
2. Distinguish between def equality and prop equality
*)

(* Definition PM_asserted (X : Exp.t) (T : Type) : Prop. Admitted.
Example example_asserted_1 (X : Exp.t) := PM_asserted X (Order 1).

Notation " '<|->' A :: T " := (PM_asserted A T)
  (at level 80, A at level 9, T at level 200, left associativity)
  : debug_pm_ops.
Example example_debug_asserted_1 (X : Exp.t) := <|-> X :: Order 0.
Example example_debug_asserted_2 (X Y Z : Exp.t) :=
  <|-> ((X <and> (Y <and> Z)) <imp> (X <and> Y)) :: Order 0.
(* We can distinguish between PM impl and normal Rocq impl *)
Example example_debug_asserted_3 {n : nat} (X Y : Exp.t) :=
  (<|-> (X <imp> Y) :: Order 0) -> (<|-> X :: Order 0) -> (<|-> Y :: Order 0). *)
