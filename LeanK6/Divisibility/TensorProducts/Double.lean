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

public import LeanK6.Divisibility.TensorProducts.Maps
public import LeanK6.Divisibility.TensorProducts.PBW
public import LeanK6.Divisibility.TensorProducts.SplitTensor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Exact factorization of the double of the exterior Hopf algebra

The exterior generators have the prescribed images in a tensor product
of two ordinary doubles. Surjectivity uses only the two spanning sets
and involutivity. Equality of the dimensions is the PBW calculation.
-/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct Kronecker
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
variable {K H ι HE : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

include hb in
theorem size : finrank K (Presented t (read b)) = Fintype.card ι ^ 2 := by
  apply le_antisymm _ (pbw_core b hb)
  rw [pow_two,← Fintype.card_prod]
  exact finrank_le_of_span_eq_top (v := (universal t (read b)).mon) (span_top hb)

local notation "D" => Presented t (read b)
local notation "P" => universal t (read b)
variable {y : Slot (ι × ι) → K} (he : y = grid (read b) (cop (read b)))

def placed : Pair (times t t) y (D ⊗[K] D) := by
  haveI := finite_presented hb
  exact he.symm ▸ together (P) (oppositePair b hb hs (P))

omit [DecidableEq ι] in
theorem placed_R (i j : ι) :
    (placed b hb hs he).R (i,j) = (P).R i ⊗ₜ[K] (P).R j := by
  subst y; rfl

omit [DecidableEq ι] in
theorem placed_A (i j : ι) :
    (placed b hb hs he).A (i,j) = (P).A i ⊗ₜ[K] flipA (read b) (P).A j := by
  subst y; rfl

include hb hs he in
theorem covers (i j : ι × ι) :
    (P).mon i ⊗ₜ[K] (P).mon j ∈ (placed b hb hs he).lift.range := by
  let R := placed b hb hs he
  have h : (P).A i.2 ⊗ₜ[K] (P).A j.2 ∈ R.lift.range := by
    have f := congrFun (flip_twice (involutive_read b hs) (P).A) j.2
    rw [← f]
    rw [flipA]
    rw [TensorProduct.tmul_sum]
    refine R.lift.range.sum_mem fun k _ => ?_
    rw [TensorProduct.tmul_smul]
    refine R.lift.range.smul_mem ?_ _
    exact ⟨genA _ _ (i.2,k),(R.liftA _).trans (placed_A b hb hs he _ _)⟩
  have hr : (P).R i.1 ⊗ₜ[K] (P).R j.1 ∈ R.lift.range :=
    ⟨genR _ _ (i.1,j.1),(R.liftR _).trans (placed_R b hb hs he _ _)⟩
  simpa only [Algebra.TensorProduct.tmul_mul_tmul] using! R.lift.range.mul_mem hr h

include hb hs he in
theorem onto : Function.Surjective (placed b hb hs he).lift := by
  let T := (placed b hb hs he).lift.range
  intro z
  change z ∈ T
  induction z using TensorProduct.inductionOn with
  | add _ _ h g => exact T.add_mem h g
  | tmul x y =>
    have h (a : D) : a ∈ (P).span := by rw [span_top hb]; trivial
    refine Submodule.span_induction₂ (p := fun x y _ _ => x ⊗ₜ[K] y ∈ T)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h x) (h y)
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact covers b hb hs he i j
    · intros; rw [TensorProduct.zero_tmul]; exact T.zero_mem
    · intros; rw [TensorProduct.tmul_zero]; exact T.zero_mem
    · intro _ _ _ _ _ _ h k; rw [TensorProduct.add_tmul]; exact T.add_mem h k
    · intro _ _ _ _ _ _ h k; rw [TensorProduct.tmul_add]; exact T.add_mem h k
    · intro a _ _ _ _ h; rw [← TensorProduct.smul_tmul']; exact T.smul_mem h a
    · intro a _ _ _ _ h; rw [TensorProduct.tmul_smul]; exact T.smul_mem h a

theorem injective_of_onto {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [Module.Finite K A] (f : A →ₐ[K] B)
    (h : finrank K A = finrank K B) (hf : Function.Surjective f) : Function.Injective f := by
  have : Module.Finite K B := Module.Finite.of_surjective f.toLinearMap hf
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := f.toLinearMap)).mpr hf

variable [Ring HE] [HopfAlgebra K HE] (be : Basis (ι × ι) K HE)
  (hbe : Fits be (times t t))
  (hee : read be = grid (read b) (cop (read b)))

def presented : Presented (times t t) (read be) ≃ₐ[K] D ⊗[K] D := by
  haveI := finite_presented hb
  haveI := finite_presented hbe
  let F := (placed b hb hs hee).lift
  have hf : Function.Surjective F := onto b hb hs hee
  refine AlgEquiv.ofBijective F ⟨?_,hf⟩
  have h : finrank K (Presented (times t t) (read be)) = finrank K (D ⊗[K] D) := by
    rw [size be hbe,Module.finrank_tensorProduct,size b hb,Fintype.card_prod,mul_pow]
  exact injective_of_onto (K:=K) (A:=Presented (times t t) (read be)) (B:=D ⊗[K] D) F h hf

end LeanK6.TraceBounds.External
