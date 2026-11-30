Require Import PM.pm.lib.lib.


Definition expr := lib.expr.
Definition is_eprop := lib.is_eprop.
Definition is_efunc := lib.is_efunc.

Open Scope debug_pf.

(* TODO:
- axioms should be derived from deep embedding... rather than being set up separately proposition. Deal with 
  the difference in the future
- defining new symbols seems very cumbersome. figure out how to do it properly
*)


Definition imp (p q : expr) : expr. Admitted.
(* TODO: define implication... *)

Axiom pp1_7 : forall (p : expr), is_eprop p -> is_eprop (<neg> p).

Axiom pp1_71 : forall (p q : expr), is_eprop p -> is_eprop q 
  -> is_eprop (p <or> q).

Axiom pp1_72 : forall (Phi Psi : expr) (p : expr),
  (* unsatisfying. this is for parameter `p`... *)
  is_eprop p
  -> is_efunc Phi -> is_efunc Psi -> is_efunc (e_Abs p t_EProp 
    ((e_App Phi p)
      <or>
     (e_App Psi p))).

Close Scope debug_pf.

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
