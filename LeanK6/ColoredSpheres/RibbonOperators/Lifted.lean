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

public import LeanK6.ColoredSpheres.RibbonOperators.Down

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Exact lifted tests on the first radical layer -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Channel
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)
  (T : Crossing k J)
local notation "S" => antipode k (A:=J)

variable {ι : Type*} [Fintype ι] (e : Basis ι k A) (d : ι → A)
  (hd : ∀ i x, reg k A (d i*x) = e.repr x i)
  (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A:=J))) (hb : Braided ρ T) (hu : UnitAction ρ)
variable {F : Type*} [Ring F] [Algebra k F] (σ : J →ₐ[k] Module.End k F)
  (q : F →ₐ[k] A) (hq : Function.Surjective q)
  (he : Equivariant σ ρ q.toLinearMap)

include hq he hd in
theorem lift_frame (hB : Braided σ T) :
    ∃ P : J ⊗[k] F, down q J P = ∑ i, frame ρ T (e i) (d i) ∧
      ∀ w, probe σ (P*w) = probe σ w := by
  classical
  choose l hl using hq
  let a : Option ι → F
    | none => 1
    | some i => l (e i)
  let b : Option ι → F
    | none => 1 - ∑ i, l (e i)*l (d i)
    | some i => l (d i)
  have h : ∑ i, a i * b i = 1 := by
    rw [Fintype.sum_option]
    simp only [a,b,one_mul,sub_add_cancel]
  refine ⟨_,?_,probe_sum σ T hB a b h⟩
  rw [Fintype.sum_option,map_add,map_sum]
  simp only [a,b,down_frame ρ T σ q he,map_sub,map_one,map_sum,map_mul q,hl,
    dual_product e d hd,sub_self]
  have hz : frame ρ T 1 0 = 0 := by simp [frame]
  rw [hz,zero_add]

variable [CharZero k] [Nontrivial A] [Module.Finite k A] (hc : ScalarInvariants ρ)
  (u : J) (hε : counit (R:=k) u = 1) (hi : ∀ h : J, h*u = counit (R:=k) h • u)

include hd hm hs hq he hc hε hi in
theorem lift_unit (hM : MultActionCompat σ) :
    ∃ (w : J ⊗[k] F) (a b : ι → F), probe ρ (down q J w) = 1 ∧
      ∀ x, probe σ w x = ∑ i, σ u (x * a i) * b i := by
  choose l hl using hq
  refine ⟨(reg k A 1) • ∑ i, test σ u (l (d i)) (l (e i)),
    fun i => l (d i),fun i => reg k A 1 • l (e i),?_,?_⟩
  · ext z
    simp only [map_smul,map_sum,down_test ρ σ q he,hl,LinearMap.smul_apply,
      LinearMap.sum_apply,probe_test ρ hm]
    exact expand_haar ρ e d hd hm hs hc u hε hi 1 z
  · intro x
    simp only [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
      probe_test σ hM,Finset.smul_sum,mul_smul_comm]

end Channel
end LeanK6.ColoredSpheres.Braid


