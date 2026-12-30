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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionPencil
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]
variable {l : U →ₐ[R] W} {r : V →ₐ[R] W}

abbrev Evaluation (R U V : Type) [CommRing R] [CommRing U] [CommRing V]
    [Algebra R U] [Algebra R V] :=
  (U →ₐ[R] R) ⊕ (V →ₐ[R] R)

namespace Pencil

variable (x y : Pencil l r)

def eval : Evaluation R U V → Homogeneous R
  | .inl f => x.near.push f.toRingHom
  | .inr g => .affine (g x.z)

theorem eval_form (h : Acyclic l r) :
    ∃ P : Form R, P.Primitive ∧
      ∀ s : Evaluation R U V, P.eval (x.eval s) (y.eval s) = 0 := by
  obtain ⟨P,hP,hU,hV⟩ := x.form y h
  refine ⟨P,hP,?_⟩
  intro s
  cases s with
  | inl f =>
    have e := Form.push_zero hU f.toRingHom
    have hf : (P.push (algebraMap R U)).push f.toRingHom = P := by
      simp only [Form.push,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        AlgHom.commutes]
      rfl
    rw [hf] at e
    exact e
  | inr g =>
    have e := Form.push_zero hV g.toRingHom
    have hg : (P.push (algebraMap R V)).push g.toRingHom = P := by
      simp only [Form.push,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        AlgHom.commutes]
      rfl
    rw [hg] at e
    simp only [away,Homogeneous.affine,Homogeneous.push,map_one] at e
    exact e

theorem axes {m : ℕ} {D E : Distance m} {a : Chart R D} {b : Chart R E}
    (h : Acyclic l r) (marks : Option (Fin m) → (V →ₐ[R] R))
    (ha : ∀ i, marks i x.z = a.val i) (hb : ∀ i, marks i y.z = b.val i)
    (s : Evaluation R U V) :
    a.axis.Linked b.axis (a.normalize.act (x.eval s)) (b.normalize.act (y.eval s)) := by
  obtain ⟨P,hP,e⟩ := x.eval_form y h
  apply Chart.linked hP _ (e s)
  intro i
  rw [← ha,← hb]
  exact e (.inr (marks i))

end Pencil

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
