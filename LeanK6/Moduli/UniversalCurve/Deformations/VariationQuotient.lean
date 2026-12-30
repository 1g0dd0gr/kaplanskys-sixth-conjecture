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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationMaximal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

def closedMap (I : Ideal X.unop) : spec (X.unop ⧸ I) ⟶ X :=
  (CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℂ I)).op

theorem quotient_local [IsLocalRing X.unop] (I : Ideal X.unop) (h : I ≠ ⊤) :
    IsLocalRing (X.unop ⧸ I) := by
  have : Nontrivial (X.unop ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  exact IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I:=I))

variable {I : Ideal X.unop} {j : B ⟶ A} {q : B ⟶ space (spec (X.unop ⧸ I))}
  (w : IsPullback j q p (send (closedMap (X:=X) I)))

include w

theorem factors (u : space Y ⟶ A) (h : ∀ a ∈ I, (toBase p u).unop.hom a = 0) :
    ∃ v, u = v ≫ j := by
  let g : Y ⟶ spec (X.unop ⧸ I) :=
    (CommAlgCat.ofHom (Ideal.Quotient.liftₐ I (toBase p u).unop.hom h)).op
  have e : u ≫ p = send g ≫ send (closedMap (X:=X) I) := by
    rw [← send_comp,← toBase_eq]
    rfl
  exact ⟨w.lift _ _ e,(w.lift_fst _ _ e).symm⟩

theorem survives (n : ¬ Congruent p F G I) : j ≫ F ≠ j ≫ G := by
  intro k
  apply n
  intro Y u h
  obtain ⟨v,rfl⟩ := factors w u h
  rw [Category.assoc,Category.assoc,k]

theorem lies_over (v : space Y ⟶ B) :
    toBase p (v ≫ j) = toBase q v ≫ closedMap (X:=X) I := by
  apply send_injective
  rw [send_comp,toBase_eq,toBase_eq,Category.assoc,w.w,Category.assoc]


theorem through_nonzero (h : Maximal (fun J => ¬ Congruent p F G J) I)
    (r : X.unop ⧸ I) (hr : r ≠ 0) :
    Congruent q (j ≫ F) (j ≫ G) (Ideal.span {r}) := by
  intro Y u hu
  rw [← Category.assoc,← Category.assoc]
  let a := (toBase p (u ≫ j)).unop.hom.toRingHom
  have z : I ≤ RingHom.ker a := by
    intro b hb
    change (toBase p (u ≫ j)).unop.hom b = 0
    rw [lies_over w]
    change (toBase q u).unop.hom (Ideal.Quotient.mk I b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
  by_contra ne
  have k : RingHom.ker a ≤ I := h.2 (fun l => ne (l _ (fun _ m => m))) z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective r
  apply hr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply k
  change (toBase p (u ≫ j)).unop.hom b = 0
  rw [lies_over w]
  exact hu _ (Ideal.subset_span (Set.mem_singleton _))

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
