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

public import LeanK6.ColoredSpheres.RibbonOperators.DirectionalValues
public import LeanK6.ColoredSpheres.BarComplex.Averaging

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Explicit matrix coefficients via the Haar map -/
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

def test (u : J) (x y : A) : J ⊗[k] A :=
  ∑ i ∈ (ℛ k u).index, (ℛ k u).left i ⊗ₜ[k] (ρ ((ℛ k u).right i) x * y)

include hm in
theorem probe_test (u : J) (x y z : A) :
    probe ρ (test ρ u x y) z = ρ u (z*x) * y := by
  rw [test,hm]
  simp only [map_sum,LinearMap.sum_apply,probe_apply,Finset.sum_mul,mul_assoc]

variable [CharZero k] [Nontrivial A] [Module.Finite k A] (hc : ScalarInvariants ρ)
  (u : J) (he : counit (R:=k) u = 1) (hi : ∀ h : J, h*u = counit (R:=k) h • u)

include hd hm hs hc he hi in
theorem expand_haar (f : Module.End k A) (z : A) :
    (reg k A 1) • ∑ i, ρ u (z*d i) * f (e i) = f z := by
  have hn := reg_idempotent_ne_zero k (1:A) one_ne_zero (one_mul _)
  rw [Finset.smul_sum]
  have ht (i : ι) : reg k A 1 • (ρ u (z*d i) * f (e i)) = f (e.repr z i • e i) := by
    rw [haar_formula ρ hm hs hc u he hi,reg_comm k z,hd,smul_mul_assoc,one_mul,
      smul_smul,← mul_assoc,mul_inv_cancel₀ hn,one_mul,map_smul]
  simp only [ht,← map_sum,e.sum_repr]

include hd hm hs hc he hi in
theorem probe_onto : Function.Surjective (probe ρ) := by
  intro f
  refine ⟨(reg k A 1) • (∑ i, test ρ u (d i) (f (e i))), ?_⟩
  ext z
  rw [map_smul,LinearMap.smul_apply,map_sum,LinearMap.sum_apply]
  simp only [probe_test ρ hm,expand_haar ρ e d hd hm hs hc u he hi]

end Channel
end LeanK6.ColoredSpheres.Braid


