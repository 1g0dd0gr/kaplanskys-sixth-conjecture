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

public import LeanK6.ColoredSpheres.RibbonOperators.Induced
public import LeanK6.ColoredSpheres.RibbonOperators.Layer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The connected fiber has no radical if the quotient attains the dimension bound -/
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

open LeanK6.TraceBounds.AntipodeTrace
variable [Module.Finite k A] [CharZero k] [IsAlgClosed k] [Nontrivial A]
  [Module.Finite k J] [IsSemisimpleRing J]
  (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A:=J)))
  (hb : Braided ρ T) (hu : UnitAction ρ) (hc : ScalarInvariants ρ)
  (ht : Function.Surjective T.drinfeld)

include hm hs hb hu hc ht in
theorem bound_of_semisimple [IsSemisimpleRing A] :
    (finrank k A)^2 ≤ finrank k J := by
  let e := Module.finBasis k A
  obtain ⟨d,hd⟩ := dual_exists e (isUnit_iff_ne_zero.mpr (semisimple_gram_ne_zero k e))
  obtain ⟨E⟩ := exists_integral (K:=k) (H:=J)
  exact (bound ρ T e d hd hm hs hb hu E hc ht).1

include hm hs hb hu hc ht in
theorem quotient_bound :
    (finrank k (A ⧸ Ring.jacobson A))^2 ≤ finrank k J ∧
    (finrank k J ≤ (finrank k (A ⧸ Ring.jacobson A))^2 → IsSemisimpleRing A) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite k A
  let q := Ideal.Quotient.mkₐ k (Ring.jacobson A)
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k _
  have hk : RingHom.ker q.toRingHom = Ring.jacobson A := Ideal.Quotient.mkₐ_ker k _
  have h0 (x : A) : q x = 0 ↔ x ∈ Ring.jacobson A := Ideal.Quotient.eq_zero_iff_mem
  haveI : Module.Finite k (A ⧸ Ring.jacobson A) :=
    Module.Finite.of_surjective q.toLinearMap hq
  haveI : Nontrivial (A ⧸ Ring.jacobson A) := by
    refine ⟨1,0,?_⟩
    intro h
    have hx := (h0 1).mp ((map_one q).trans h)
    have hz := (jacobson_iff_reg k _).mp hx 1
    rw [one_mul] at hz
    exact reg_idempotent_ne_zero k (1:A) one_ne_zero (one_mul _) hz
  obtain ⟨σ,H⟩ := induced ρ q hq (fun g x hx =>
    (h0 _).mpr (jacobson_stable ρ hm hs g ((h0 _).mp hx)))
  let e := Module.finBasis k (A ⧸ Ring.jacobson A)
  obtain ⟨d,hd⟩ := dual_exists e (isUnit_iff_ne_zero.mpr (semisimple_gram_ne_zero k e))
  obtain ⟨E⟩ := exists_integral (K:=k) (H:=J)
  have hM := induced_mul σ ρ q hq H hm
  have hB := induced_braided σ T ρ q hq H hb
  have hU := induced_unit σ ρ q H hu
  have hC := induced_scalars σ ρ q hq H E.e E.eps E.left hc
  refine ⟨(bound σ T e d hd hM hs hB hU E hC ht).1,?_⟩
  intro hl
  apply semisimple_of_layer ρ hm hs hc
  rintro ⟨z,hz,hz'⟩
  rw [← hk] at hz'
  obtain ⟨x,hx,hx',hinv⟩ := layer_invariant σ T e d hd hM hs hB hU ρ q hq H E hC ht hm hb hl
    ((h0 z).mpr hz) hz'
  rw [hk] at hx'
  exact ⟨x,(h0 x).mp hx,hx',fun h => by rw [hinv,sub_self]; exact Submodule.zero_mem _⟩

end Channel
end LeanK6.ColoredSpheres.Braid
