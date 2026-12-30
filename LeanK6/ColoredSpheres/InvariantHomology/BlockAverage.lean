/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The invariant separability element used for averaging right-module maps.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.BlockDual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace MatrixBlocks
variable {A : Type*} [Ring A] [Algebra k A] [CharZero k] [IsAlgClosed k]
  [IsSemisimpleRing A] [Module.Finite k A]

theorem split (ρ : J →ₐ[k] Module.End k A) (hm : MultActionCompat ρ)
    (hs : Function.Involutive (antipode k (A:=J))) :
    ∃ s : SplitMul k A, ∀ (x : A) (h : J), s.sec (ρ h x) =
      ∑ j ∈ (ℛ k h).index, TensorProduct.map (ρ ((ℛ k h).left j))
        (ρ ((ℛ k h).right j)) (s.sec x) := by
  obtain ⟨n,d,hd,⟨E⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  let e := units E
  let v := dual E
  have hv := dual_pairing E hd
  let s : A →ₗ[k] A ⊗[k] A :=
    { toFun := fun x => ∑ i, (x * e i) ⊗ₜ[k] v i
      map_add' := by intro x y; simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Algebra.smul_mul_assoc, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
  have sl (x : A) : s x = ∑ i, (x * e i) ⊗ₜ[k] v i := rfl
  have sr (x : A) : s x = ∑ i, e i ⊗ₜ[k] (v i * x) := dual_central e v hv x
  refine ⟨⟨s, ?_, ?_, ?_⟩,dual_section_equivariant ρ hm hs e v hv⟩
  · intro x
    rw [sl, map_sum]
    simp only [LinearMap.mul'_apply, mul_assoc, ← Finset.mul_sum, dual_product e v hv, mul_one]
  · intro a x
    rw [sl, sl, map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply, mul_assoc]
  · intro x a
    rw [sr, sr, map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply, mul_assoc]

end MatrixBlocks
end Divisibility.InvariantHomology
