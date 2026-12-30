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

public import LeanK6.ColoredSpheres.RibbonOperators.Rank
public import LeanK6.ColoredSpheres.RibbonOperators.Resolution
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The dimension bound and rigidity at equality -/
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

open LeanK6.TraceBounds.AntipodeTrace
variable [Module.Finite k J] [Module.Finite k A] [CharZero k] [Nontrivial A]
  (E : Integral k J) (hc : ScalarInvariants ρ) (ht : Function.Surjective T.drinfeld)

include hd hm hs hb hu E hc ht in
theorem bound :
    (finrank k A)^2 ≤ finrank k J ∧
    (finrank k J ≤ (finrank k A)^2 → ∀ w : J ⊗[k] A,
       probe ρ w = 0 → (∑ i, frame ρ T (e i) (d i)) * w = 0) := by
  let P := gate ρ T e d hs
  let L := LinearMap.range (Algebra.lmul k _ P)
  let f := (probe ρ).comp L.subtype
  have hp (x : J ⊗[k] A) : P*x ∈ L := ⟨x,rfl⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := probe_onto ρ e d hd hm hs hc E.e E.eps E.left z
    exact ⟨⟨_,hp x⟩,probe_gate ρ T e d hd hm hs hb x⟩
  have hL : finrank k L = finrank k J := rank_gate ρ T e d hd hm hs hb hu E hc ht
  have hA : finrank k (Module.End k A) = (finrank k A)^2 := by
    change finrank k (A →ₗ[k] A) = _
    rw [Module.finrank_linearMap,pow_two]
  have hle := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,hA,hL] at hle
  refine ⟨hle,?_⟩
  intro h w hw
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=f) (hL.trans ((le_antisymm h hle).trans hA.symm))).mpr hf
  have hk : (⟨P*w,hp w⟩ : L) = 0 := by
    apply hi
    rw [map_zero]
    exact (probe_gate ρ T e d hd hm hs hb w).trans hw
  rw [← gate_frames ρ T e d hd hm hs]
  exact congrArg Subtype.val hk

end Channel
end LeanK6.ColoredSpheres.Braid

