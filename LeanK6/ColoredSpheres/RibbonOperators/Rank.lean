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

public import LeanK6.ColoredSpheres.RibbonOperators.Monodromy
public import LeanK6.ColoredSpheres.BarComplex.Averaging
public import LeanK6.ColoredSpheres.Meridians.RegularMeridian

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Trace of the braided idempotent from factorizability -/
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
open LeanK6.IntegralTensors.RegularMeridian (regular_projector)
variable [Module.Finite k J] [Module.Finite k A]

theorem trace_tensor (g : J) (x : A) : reg k (J ⊗[k] A) (g ⊗ₜ[k] x) = reg k J g * reg k A x := by
  change LinearMap.trace k _ (Algebra.lmul k _ (g ⊗ₜ[k] x)) =
    LinearMap.trace k _ (Algebra.lmul k J g) * LinearMap.trace k _ (Algebra.lmul k A x)
  rw [← LinearMap.trace_tensorProduct']
  congr 1
  apply TensorProduct.ext'
  intro h y
  exact Algebra.TensorProduct.tmul_mul_tmul g h x y

theorem trace_frame (x y : A) :
    reg k (J ⊗[k] A) (frame ρ T x y) =
    reg k A (ρ (T.drinfeld (reg k J)) x * y) := by
  simp only [frame,map_sum,trace_tensor,T.drinfeld_apply,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,Finset.sum_mul,smul_mul_assoc,smul_eq_mul]

variable [CharZero k] [Nontrivial A] (E : Integral k J) (hc : ScalarInvariants ρ)
  (ht : Function.Surjective T.drinfeld)

include hd hm hs E hc ht in
theorem trace_gate : reg k (J ⊗[k] A) (gate ρ T e d hs) = (finrank k J : k) := by
  rw [gate_frames ρ T e d hd hm hs,map_sum]
  have proj : T.drinfeld (reg k J) = (finrank k J : k) • E.e := regular_projector T E hs ht
  simp only [trace_frame,proj,map_smul,LinearMap.smul_apply,
    haar_formula ρ hm hs hc E.e E.eps E.left,smul_mul_assoc,one_mul]
  have hx := dual_expansion e d hd 1
  simp only [one_mul] at hx
  have H := congrArg (reg k A) hx
  simp only [map_sum,map_smul,smul_eq_mul] at H
  simp only [← smul_smul,← Finset.smul_sum]
  simp only [map_smul,smul_eq_mul]
  rw [H,inv_mul_cancel₀ (reg_idempotent_ne_zero k (1:A) one_ne_zero (one_mul _)),mul_one]

theorem rank_idem {B : Type*} [Ring B] [Algebra k B] [Module.Finite k B] (p : B)
    (hp : p*p = p) : reg k B p = (finrank k (LinearMap.range (Algebra.lmul k B p)) : k) := by
  let f : Module.End k B := Algebra.lmul k B p
  have H : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    ext ⟨x,y,hy⟩
    subst x
    change p * (p * y) = p*y
    rw [← mul_assoc,hp]
  change LinearMap.trace k B ((LinearMap.range f).subtype.comp f.rangeRestrict) = _
  rw [LinearMap.trace_comp_comm',H,LinearMap.trace_id]

include hd hm hs hb hu E hc ht in
theorem rank_gate :
    finrank k (LinearMap.range (Algebra.lmul k _ (gate ρ T e d hs))) = finrank k J := by
  have H := trace_gate ρ T e d hd hm hs E hc ht
  rw [rank_idem _ (gate_idempotent ρ T e d hd hm hs hb hu)] at H
  exact Nat.cast_injective (R:=k) H

end Channel
end LeanK6.ColoredSpheres.Braid
