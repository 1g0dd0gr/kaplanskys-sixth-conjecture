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

public import LeanK6.InvariantTensors.TensorOrbits.Stable
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The invariant inverse on the quotient algebra of the orbit closure -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial
open scoped TensorProduct
variable {I J : Type*} [Fintype I] (d : I → ℕ) (s t : J → List I)
    {K : Type*} [Field K] [Infinite K] (O : Type*) [CommRing O] [Algebra O K]
    (a : Coefficient d s t → K)

theorem coaction_C (x : O) :
    coaction d s t O a (C x) = algebraMap O (productRing d s t O a) x := by
  unfold coaction moved
  rw [eval₂Hom_C,RingHom.comp_apply]
  exact Algebra.TensorProduct.includeRight.commutes x

def coactionAlg : MvPolynomial (Coefficient d s t) O →ₐ[O] productRing d s t O a :=
  { coaction d s t O a with
    commutes' := fun x => coaction_C d s t O a x }

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

theorem kernel_inclusion :
    RingHom.ker (restriction d s t O a).rangeRestrict.toRingHom ≤
      RingHom.ker (coactionAlg d s t O a).toRingHom := by
  intro P hp
  apply stable d s t O a
  change (restriction d s t O a).rangeRestrict P = 0 at hp
  exact congrArg (fun y : model d s t O a => (y : Coord d K)) hp

/-- Descend the coaction through the surjection defining Z. -/
def quotient_coaction : model d s t O a →ₐ[O] productRing d s t O a :=
  AlgHom.liftOfSurjective (restriction d s t O a).rangeRestrict
    (restriction d s t O a).rangeRestrict_surjective
    (coactionAlg d s t O a) (kernel_inclusion d s t O a)

theorem quotient_coaction_apply (P : MvPolynomial (Coefficient d s t) O) :
    quotient_coaction d s t O a ((restriction d s t O a).rangeRestrict P) =
      coaction d s t O a P  := by
  exact AlgHom.liftOfSurjective_apply (restriction d s t O a).rangeRestrict
    (restriction d s t O a).rangeRestrict_surjective
    (coactionAlg d s t O a) (kernel_inclusion d s t O a) P

/-- If the special fibre were empty, an inverse would be a regular
function on Z. Its invariance follows from the O-linearity of the two
maps from O[Z] to O[G] ⊗ O[Z], since inverses are unique. -/
theorem inverse_invariant (π : O) (hu : IsUnit (algebraMap O (model d s t O a) π)) :
    ∃ P : MvPolynomial (Coefficient d s t) O,
      algebraMap O (model d s t O a) π * (restriction d s t O a).rangeRestrict P = 1 ∧
      coaction d s t O a P =
        Algebra.TensorProduct.includeRight ((restriction d s t O a).rangeRestrict P) := by
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨P,hP⟩ := (restriction d s t O a).rangeRestrict_surjective x
  refine ⟨P,by rw [hP,hx],?_⟩
  rw [← quotient_coaction_apply,hP]
  let T := productRing d s t O a
  have he (f : model d s t O a →ₐ[O] T) : algebraMap O T π * f x = 1 := by
    rw [← f.commutes,← map_mul,hx,map_one]
  exact left_inv_eq_right_inv (by rw [mul_comm]; exact he _) (he _)

end LeanK6.IntegralTensors.Orbit.Split
