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

(* TODO: make sure that `e_App` checkes types before actually computing *)

(* How to express that implication is also a efunc? *)
Definition imp (p q : expr) : expr. Admitted.
(* TODO: define implication... *)

Axiom pp1_7 : forall (p : expr), is_eprop p -> is_eprop (<neg> p).

Axiom pp1_71 : forall (p q : expr), is_eprop p -> is_eprop q 
  -> is_eprop (p <or> q).

Axiom pp1_72 : forall (Phi Psi : expr) (p : expr),
  (* unsatisfying. this is for parameter `p`... *)
  is_eprop p -> is_efunc Phi -> is_efunc Psi 
  -> is_efunc (e_Abs p t_EProp ((e_App Phi p)
    <or> (e_App Psi p))).

Close Scope debug_pf.
