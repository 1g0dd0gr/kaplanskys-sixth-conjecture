/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module
public import LeanK6.TensorNorms.SimpleObjects.MarkedClosureDuality

@[expose] public section
noncomputable section

namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Closure
open scoped Kronecker

section Physical

variable (K A : Type) [Field K] [Fintype A] [DecidableEq A]

theorem physical_zig :
    perm K (Equiv.prodPUnit A) *
      (((1 : Matrix A A K) ⊗ₖ Duality.cap K A) * (perm K (Equiv.prodAssoc A A A) *
      ((Duality.cup K A ⊗ₖ (1 : Matrix A A K)) * perm K (Equiv.punitProd A).symm))) = 1 := by
  ext i j
  rw [perm_mul_entry, ← Matrix.mul_assoc _ _ (perm K (Equiv.punitProd A).symm),
    ← Matrix.mul_assoc _ _ (perm K (Equiv.punitProd A).symm), mul_perm_entry, Matrix.mul_apply]
  simp only [perm_mul_entry]
  simp [Fintype.sum_prod_type, Matrix.one_apply, Duality.cup, Duality.cap]

theorem physical_zag :
    perm K (Equiv.punitProd A) *
      ((Duality.cap K A ⊗ₖ (1 : Matrix A A K)) * (perm K (Equiv.prodAssoc A A A).symm *
      (((1 : Matrix A A K) ⊗ₖ Duality.cup K A) * perm K (Equiv.prodPUnit A).symm))) = 1 := by
  ext i j
  rw [perm_mul_entry, ← Matrix.mul_assoc _ _ (perm K (Equiv.prodPUnit A).symm),
    ← Matrix.mul_assoc _ _ (perm K (Equiv.prodPUnit A).symm), mul_perm_entry, Matrix.mul_apply]
  simp only [perm_mul_entry]
  simp [Fintype.sum_prod_type, Matrix.one_apply, Duality.cup, Duality.cap]
  simp [eq_comm]

end Physical

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
set_option maxRecDepth 3500

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {u v : W S} (C : WordRoute (K := K) D F .unit (u.tensor v))
  (E : WordRoute (K := K) D F (v.tensor u) .unit)

def zig : WordRoute (K := K) D F u u :=
  ((((leftIn D F u).comp (C.left u)).comp (forward D F u v u)).comp
    (E.right u)).comp (rightOut D F u)

def zag : WordRoute (K := K) D F v v :=
  ((((rightIn D F v).comp (C.right v)).comp (backward D F v u v)).comp
    (E.left v)).comp (leftOut D F v)

variable {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {L : S → Letter.{0} t (read b)} {P : Setup hb hs L D F} {x : D.Entry F → K}

local notation "X" => W.obj hs L hb
variable {C E}


theorem zig_on_display
    {c : Matrix ((X u).V × (X v).V) Unit K} {d : Matrix Unit ((X v).V × (X u).V) K}
    (h : P.Displays x) (hc : Evaluates P C x c) (hd : Evaluates P E x d)
    (he : perm K (Equiv.prodPUnit (X u).V) *
      (((1 : Matrix (X u).V (X u).V K) ⊗ₖ d) * (perm K (Equiv.prodAssoc (X u).V (X v).V (X u).V) *
      ((c ⊗ₖ (1 : Matrix (X u).V (X u).V K)) * perm K (Equiv.punitProd (X u).V).symm))) = 1) (e : S) :
    (zig C E).coeff x e = (refl D F u).coeff x e := by
  have hz := ((((eval_leftIn h u).comp (hc.left u)).comp (evaluates_forward h u v u)).comp
    (hd.right u)).comp (eval_rightOut h u)
  exact hz.eq_coeff ((congrArg (fun Z => Evaluates P (refl D F u) x Z) he).mpr
    (evaluates_refl P x u)) e

theorem zag_on_display
    {c : Matrix ((X u).V × (X v).V) Unit K} {d : Matrix Unit ((X v).V × (X u).V) K}
    (h : P.Displays x) (hc : Evaluates P C x c) (hd : Evaluates P E x d)
    (he : perm K (Equiv.punitProd (X v).V) *
      ((d ⊗ₖ (1 : Matrix (X v).V (X v).V K)) * (perm K (Equiv.prodAssoc (X v).V (X u).V (X v).V).symm *
      (((1 : Matrix (X v).V (X v).V K) ⊗ₖ c) * perm K (Equiv.prodPUnit (X v).V).symm))) = 1) (e : S) :
    (zag C E).coeff x e = (refl D F v).coeff x e := by
  have hz := ((((eval_rightIn h v).comp (hc.right v)).comp (evaluates_backward h v u v)).comp
    (hd.left v)).comp (eval_leftOut h v)
  exact hz.eq_coeff ((congrArg (fun Z => Evaluates P (refl D F v) x Z) he).mpr
    (evaluates_refl P x v)) e

end LeanK6.Tree.WordRoute

namespace LeanK6.Simple.Data

open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Closure

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

local notation "X" => W.obj hs T.L hb

theorem closure_duality_left (u : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    (zig (cupLeft T.shape T.rules u) (capLeft T.shape T.rules u)).coeff y e = 1 ∧
    (zag (cupLeft T.shape T.rules u) (capLeft T.shape T.rules u)).coeff y e = 1 := by
  constructor
  · refine T.wordRoutes_closure _ (refl _ _ u) ?_ y hy e
    intro g hg
    have h := T.markedWordGauge_displays g hg
    exact zig_on_display h (eval_cupLeft h u) (eval_capLeft h u) (physical_zig K (X u).V)
  · refine T.wordRoutes_closure _ (refl _ _ u.dual) ?_ y hy e
    intro g hg
    have h := T.markedWordGauge_displays g hg
    exact zag_on_display h (eval_cupLeft h u) (eval_capLeft h u) (physical_zag K (X u).V)

theorem closure_duality_right (u : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    (zig (cup T.shape T.rules u) (cap T.shape T.rules u)).coeff y e = 1 ∧
    (zag (cup T.shape T.rules u) (cap T.shape T.rules u)).coeff y e = 1 := by
  constructor
  · refine T.wordRoutes_closure _ (refl _ _ u.dual) ?_ y hy e
    intro g hg
    have h := T.markedWordGauge_displays g hg
    exact zig_on_display h (eval_cup h u) (eval_cap h u) (physical_zig K (X u).V)
  · refine T.wordRoutes_closure _ (refl _ _ u) ?_ y hy e
    intro g hg
    have h := T.markedWordGauge_displays g hg
    exact zag_on_display h (eval_cup h u) (eval_cap h u) (physical_zag K (X u).V)

end LeanK6.Simple.Data
end
