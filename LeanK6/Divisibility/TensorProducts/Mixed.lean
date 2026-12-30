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

public import LeanK6.Divisibility.TensorProducts.Strand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The co-opposite lift of a Yetter–Drinfeld module. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct
set_option maxHeartbeats 800000
variable {K H ι B : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] {t : Table ι} [Ring B] [Algebra K B]
  (b : Basis ι K H) (hb : Fits b t)

def march (x : Slot ι → K) (R : ι → B) (g : ι) : H ⊗[K] B :=
  ∑ a, ∑ c, comul x g a c • (b a ⊗ₜ[K] R c)

include hb in
theorem mixed_iff (x : Slot ι → K) (R A : ι → B) (g : ι) :
    (∀ r, (∑ a, ∑ c, ∑ u, (comul x g a c * (t.mulCoeff u c r : K)) • (A u * R a)) =
      ∑ a, ∑ c, ∑ u, (comul x g a c * (t.mulCoeff a u r : K)) • (R c * A u)) ↔
    strand b A * march b (cop x) R g = march b x R g * strand b A := by
  have eq : march b (cop x) R g =
      ∑ a, ∑ c, comul x g a c • (b c ⊗ₜ[K] R a) := Finset.sum_comm
  rw [eq]
  have h (r : ι) :
      slice b r (strand b A * (∑ a, ∑ c, comul x g a c • (b c ⊗ₜ[K] R a))) =
        ∑ a, ∑ c, ∑ u, (comul x g a c * (t.mulCoeff u c r : K)) • (A u * R a) := by
    simp only [Finset.mul_sum,mul_smul_comm]
    simp only [strand,Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul,map_sum,map_smul,
      slice_apply,hb.2,Finset.smul_sum,smul_smul]
  have k (r : ι) :
      slice b r (march b x R g * strand b A) =
        ∑ a, ∑ c, ∑ u, (comul x g a c * (t.mulCoeff a u r : K)) • (R c * A u) := by
    simp only [march,Finset.sum_mul,smul_mul_assoc]
    simp only [strand,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,map_sum,map_smul,
      slice_apply,hb.2,Finset.smul_sum,smul_smul]
  exact ⟨fun he => slice_ext b (fun r => (h r).trans ((he r).trans (k r).symm)),
    fun he r => (h r).symm.trans ((congrArg (slice b r) he).trans (k r))⟩

variable (P : Pair t (read b) B) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

include hb hs in
theorem flip_mixed (g : ι) :
    strand b (flipA (read b) P.A) * march b (read b) P.R g =
      march b (cop (read b)) P.R g * strand b (flipA (read b) P.A) := by
  have h := (mixed_iff b hb (read b) P.R P.A g).mp (P.mixed g)
  rw [← mul_one (strand b _ * _),← undo_right b P hs,mul_assoc,← mul_assoc (march b _ _ _),
    ← h,← mul_assoc,← mul_assoc,undo_left b P hs,one_mul]

variable [DecidableEq ι]

def oppositePair (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Pair t (read b) B) [Module.Finite K B] : Pair t (cop (read b)) B where
  R := P.R
  A := flipA (read b) P.A
  unit := P.unit
  mul := P.mul
  counital := by
    let Q := Pair.opposite b hb hs P (Module.finBasis K B)
    have h := congrArg (MulOpposite.opLinearEquiv K).symm Q.counital
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  co i j := by
    let Q := Pair.opposite b hb hs P (Module.finBasis K B)
    have h := congrArg (MulOpposite.opLinearEquiv K).symm (Q.co j i)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  mixed g := (mixed_iff b hb _ _ _ g).mpr (flip_mixed b hb P hs g)

end LeanK6.TraceBounds.External
