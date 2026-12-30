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

public import LeanK6.ColoredSpheres.BarComplex.Invariant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.2–3.3: an equivariant bimodule splitting of multiplication

The separability element is constructed using the regular trace. Moving the action
through this trace pairing puts an antipode on the other factor. This proves
equivariance of the section.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres
variable {k J F : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [Ring F] [Algebra k F] (ρ : J →ₐ[k] Module.End k F)
  (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A := J)))
  {ι : Type*} [Fintype ι]
  (e : Basis ι k F) (d : ι → F) (hd : ∀ i x, reg k F (d i * x) = e.repr x i)

include hm hs hd in
theorem dual_slide (h : J) :
    (∑ i, ρ h (e i) ⊗ₜ[k] d i) = ∑ j, e j ⊗ₜ[k] ρ (antipode k h) (d j) := by
  calc
    _ = ∑ i, ∑ j, e.repr (ρ h (e i)) j • e j ⊗ₜ[k] d i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, e.sum_repr]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs =>
        rw [← dual_expansion e d hd (ρ (antipode k h) (d j)), TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [reg_covariant ρ hm hs,hs _,hd,TensorProduct.tmul_smul]

include hm hs hd in
theorem dual_section_equivariant (x : F) (h : J) :
    (∑ i, (ρ h x * e i) ⊗ₜ[k] d i) =
    ∑ j ∈ (ℛ k h).index, TensorProduct.map (ρ ((ℛ k h).left j)) (ρ ((ℛ k h).right j))
      (∑ i, (x * e i) ⊗ₜ[k] d i) := by
  simp only [act_mul ρ hm (ℛ k h),TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let f := (ρ ((ℛ k h).left j)).comp (LinearMap.mulLeft k x)
  have he := congrArg (f.rTensor F) (dual_slide ρ hm hs e d hd (antipode k ((ℛ k h).right j)))
  simp only [map_sum,LinearMap.rTensor_tmul,hs _] at he
  simp only [map_sum,TensorProduct.map_tmul]
  exact he

include hm hs in
/-- For a semisimple ordinary algebra with involutive Hopf action the
multiplication admits a splitting in the representation category. -/
theorem equivariant_split [DecidableEq ι] [CharZero k] [IsAlgClosed k] [IsSemisimpleRing F] (e : Basis ι k F) :
    ∃ s : SplitMul k F, ∀ (x : F) (h : J), s.sec (ρ h x) =
      ∑ j ∈ (ℛ k h).index, TensorProduct.map (ρ ((ℛ k h).left j))
        (ρ ((ℛ k h).right j)) (s.sec x) := by
  haveI : Module.Finite k F := Module.Finite.of_basis e
  obtain ⟨v,hv⟩ := dual_exists e (isUnit_iff_ne_zero.mpr (semisimple_gram_ne_zero k e))
  let s : F →ₗ[k] F ⊗[k] F :=
    { toFun := fun x => ∑ i, (x * e i) ⊗ₜ[k] v i
      map_add' := by intro x y; simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Algebra.smul_mul_assoc, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
  have sl (x : F) : s x = ∑ i, (x * e i) ⊗ₜ[k] v i := rfl
  have sr (x : F) : s x = ∑ i, e i ⊗ₜ[k] (v i * x) :=
    dual_central e v hv x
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

include hm hs in
theorem equivariant_split_of_finite [CharZero k] [IsAlgClosed k] [IsSemisimpleRing F] [Module.Finite k F] :
    ∃ s : SplitMul k F, ∀ (x : F) (h : J), s.sec (ρ h x) =
      ∑ j ∈ (ℛ k h).index, TensorProduct.map (ρ ((ℛ k h).left j))
        (ρ ((ℛ k h).right j)) (s.sec x) :=
  equivariant_split ρ hm hs (Module.finBasis k F)

end LeanK6.ColoredSpheres

