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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Faces

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

namespace Principal
variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable (s : Set I)

def faceIdeal : Ideal (space p).Coord :=
  Ideal.span (variableAt p '' s)

def restrictToFace : (space p).Coord →ₐ[ℂ] (face p s).Coord :=
  Affine.evaluate (embed p s (face p s).universal)

theorem restriction_zero {i : I} (hi : i ∈ s) : restrictToFace p s (variableAt p i) = 0 :=
  (evaluate_variable p _ _).trans (embed_zero p s _ hi)

theorem restriction_free (i : Rest s) : restrictToFace p s (variableAt p i.val) =
    variableAt (restrictPoly p s) i :=
  (evaluate_variable p _ _).trans (embed_free p s _ i)

theorem restriction_epi {f g : (face p s).Coord →ₐ[ℂ] R}
    (eq : f.comp (restrictToFace p s) = g.comp (restrictToFace p s)) : f = g := by
  apply ext_read
  intro i
  rw [← restriction_free]
  exact DFunLike.congr_fun eq _

theorem restriction_ker : faceIdeal p s ≤ RingHom.ker (restrictToFace p s).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,h,rfl⟩
  exact restriction_zero p s h

def projection : (space p).Coord →ₐ[ℂ] (space p).Coord ⧸ faceIdeal p s :=
  Ideal.Quotient.mkₐ ℂ (faceIdeal p s)

def quotientMap : ((space p).Coord ⧸ faceIdeal p s) →ₐ[ℂ] (face p s).Coord :=
  Ideal.Quotient.liftₐ _ (restrictToFace p s) (fun _ h => restriction_ker p s h)

theorem projection_zero (i : I) (h : i ∈ s) : projection p s (variableAt p i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,h,rfl⟩)

def inversePoint : (face p s).Pt ((space p).Coord ⧸ faceIdeal p s) :=
  coordinates p s (Affine.push (projection p s) (space p).universal) (projection_zero p s)

def inverseMap : (face p s).Coord →ₐ[ℂ] (space p).Coord ⧸ faceIdeal p s :=
  Affine.evaluate (inversePoint p s)

theorem inverse_comp :
    (inverseMap p s).comp (restrictToFace p s) = projection p s := by
  refine ext_read p (R := (space p).Coord ⧸ faceIdeal p s) (f := (inverseMap p s).comp (restrictToFace p s)) (g := projection p s) ?_
  intro i
  rw [AlgHom.comp_apply]
  by_cases h : i ∈ s
  · rw [restriction_zero _ _ h,map_zero,projection_zero _ _ i h]
  · rw [restriction_free p s ⟨i,h⟩]
    exact evaluate_variable (restrictPoly p s) (inversePoint p s) ⟨i,h⟩

theorem quotient_comp :
    (quotientMap p s).comp (projection p s) = restrictToFace p s := rfl

theorem quotient_left : Function.LeftInverse (inverseMap p s) (quotientMap p s) := by
  have e : (inverseMap p s).comp (quotientMap p s) = AlgHom.id ℂ _ := by
    apply Ideal.Quotient.algHom_ext
    change ((inverseMap p s).comp (quotientMap p s)).comp (projection p s) = projection p s
    exact inverse_comp p s
  exact fun z => DFunLike.congr_fun e z

theorem quotient_right : Function.RightInverse (inverseMap p s) (quotientMap p s) := by
  have e : (quotientMap p s).comp (inverseMap p s) = AlgHom.id ℂ _ := by
    apply restriction_epi p s
    change (quotientMap p s).comp ((inverseMap p s).comp (restrictToFace p s)) =
      restrictToFace p s
    rw [inverse_comp,quotient_comp]
  exact fun z => DFunLike.congr_fun e z

def quotientEquiv : ((space p).Coord ⧸ faceIdeal p s) ≃ₐ[ℂ] (face p s).Coord where
  toFun := quotientMap p s
  map_add' := map_add _
  map_mul' := map_mul _
  map_smul' := map_smul _
  invFun := inverseMap p s
  left_inv := quotient_left p s
  right_inv := quotient_right p s

theorem face_reduced : IsReduced ((space p).Coord ⧸ faceIdeal p s) := by
  let : IsReduced (face p s).Coord := reduced _
  exact isReduced_of_injective (quotientEquiv p s) (quotientEquiv p s).injective

end Principal

end LeanK6.Divisibility.RootAlgebra
end
