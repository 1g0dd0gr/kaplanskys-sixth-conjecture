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
A connected étale algebra in Rep J has squared dimension at most dim J. At equality, all local modules satisfy the operator identities of the regular one.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Monodromy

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

variable {A U V : Type*} [Ring A] [Algebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}
  {T : Crossing k J}
variable [CharZero k] [IsAlgClosed k] [Nontrivial A] [Module.Finite k A]
  [Module.Finite k J] [IsSemisimpleRing J]
  (H : ConnectedEtale ρ T) (hs : Function.Involutive (antipode k (A:=J)))
  (ht : Function.Surjective T.drinfeld)
  (maximal : finrank k J ≤ (finrank k A)^2)

include H hs ht in
/-- The dimension estimate and the rigidity at equality, for every local module. -/
theorem ConnectedEtale.rigidity :
    (finrank k A)^2 ≤ finrank k J ∧
      (finrank k J ≤ (finrank k A)^2 → ∀ {W : Type*} [AddCommGroup W] [Module k W]
        {γ : J →ₐ[k] Module.End k W} (M : RightAction ρ γ), M.Local T →
        ∀ w : J ⊗[k] A, Channel.probe ρ w = 0 → M.evaluate w = 0) := by
  let e := Module.finBasis k A
  obtain ⟨d,hd⟩ := H.trace_basis e
  obtain ⟨E⟩ := exists_integral (K:=k) (H:=J)
  obtain ⟨le,kill⟩ := Channel.bound ρ T e d hd H.mult hs H.braided H.unit E H.connected ht
  refine ⟨le,?_⟩
  intro h W _ _ γ M hM w hw
  rw [← M.evaluate_frames hM _ _ (dual_product e d hd),kill h w hw,map_zero]

namespace RightAction
variable {ι : Type*} [Fintype ι] (e : Basis ι k A) (d : ι → A)
  (hd : ∀ i x, reg k A (d i*x) = e.repr x i)
  (E : Integral k J)
  (M : RightAction ρ α)

include H hs ht maximal hd in
/-- Every vector in any local module over a maximal connected étale algebra
is an explicit sum of right translates of invariant vectors. -/
theorem haar_decomposition (hM : M.Local T) (z : U) :
    reg k A 1 • ∑ i, M.act (α E.e (M.act z (d i))) (e i) = z := by
  let w := reg k A 1 • ∑ i, Channel.test ρ E.e (d i) (e i)
  have hw : Channel.probe ρ w = 1 := by
    ext x
    simp only [w,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
      Channel.probe_test ρ H.mult]
    exact Channel.expand_haar ρ e d hd H.mult hs H.connected E.e E.eps E.left 1 x
  have h : M.evaluate (w-1) = 0 :=
    (H.rigidity hs ht).2 maximal M hM (w-1) (by rw [map_sub,hw,Channel.probe_one,sub_self])
  rw [map_sub,M.evaluate_one,sub_eq_zero] at h
  have hh := LinearMap.congr_fun h z
  simp only [w,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
    M.evaluate_test] at hh
  exact hh

end RightAction
end Divisibility.InvariantHomology
