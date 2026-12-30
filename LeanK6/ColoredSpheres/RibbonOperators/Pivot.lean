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

public import LeanK6.ColoredSpheres.RibbonOperators.Balance
public import LeanK6.ColoredSpheres.RibbonOperators.Block

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Balanced monodromy on modules and restriction of the twist exponent
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Crossing
variable (T : Crossing k J)
local notation "S" => antipode k (A:=J)
open LeanK6.TraceBounds.Diagonal LeanK6.PeriodMaps.InvariantIntegral
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z)

theorem one_pair (x y : J) :
    pairAction a b (x ⊗ₜ[k] y) = TensorProduct.map (a x) (b y) := by
  ext u v
  exact pairAction_tmul a b x y u v

theorem block_balance (hs : Function.Involutive S) (z : X ⊗[k] Y) :
    pair a b T.curl (T.fullTurn a b z) = TensorProduct.map (a T.curl) (b T.curl) z := by
  rw [pair_eq,fullTurn_eq,← mul_apply_eq_comp,← map_mul,T.curl_comul hs,one_pair]

theorem fullTurn_twist (hs : Function.Involutive S) (z : X ⊗[k] Y) :
    T.fullTurn a b z = pair a b T.twist (TensorProduct.map (a T.curl) (b T.curl) z) := by
  rw [← T.block_balance a b hs z,← mul_apply_eq_comp,← map_mul,T.twist_curl hs,map_one]
  rfl

theorem fullTurn_trivial (hs : Function.Involutive S) (z : X ⊗[k] Y)
    (ha : a T.curl = 1) (hb : b T.curl = 1) :
    T.fullTurn a b z = pair a b (S (T.reverse hs).curl) z := by
  rw [T.fullTurn_twist a b hs,ha,hb,TensorProduct.map_one,T.antipode_reverse_curl hs]
  rfl

theorem mono_commute :
    Commute T.monodromy (comul (R:=k) (A:=J) T.curl) := by
  let E := Algebra.TensorProduct.comm k J J
  have h := congrArg E (T.inter_raw T.curl)
  rw [map_mul,map_mul] at h
  have hv : E (TensorProduct.comm k J J (comul T.curl)) = comul T.curl :=
    (TensorProduct.comm k J J).symm_apply_apply _
  rw [hv] at h
  have hf : E T.raw = T.flip := T.flip_raw
  rw [hf] at h
  change T.flip * TensorProduct.comm k J J (comul T.curl) = comul T.curl * T.flip at h
  change T.monodromy * _ = _ * T.monodromy
  rw [monodromy,mul_assoc,T.inter_raw,← mul_assoc,h,mul_assoc]

theorem monodromy_pow (hs : Function.Involutive S) {m : ℕ} (h : T.curl ^ m = 1) :
    T.monodromy ^ m = 1 := by
  have e := congrArg (fun x => x ^ m) (T.curl_comul hs)
  have hp : (comul (R:=k) T.curl) ^ m = 1 := by
    change (Bialgebra.comulAlgHom k J T.curl) ^ m = 1
    rw [← map_pow,h,map_one]
  rw [T.mono_commute.symm.mul_pow,hp,one_mul,
    Algebra.TensorProduct.tmul_pow,h,← Algebra.TensorProduct.one_def] at e
  exact e

theorem fullTurn_pow (hs : Function.Involutive S) {m : ℕ} (h : T.curl ^ m = 1) :
    (T.fullTurn a b)^m = 1 := by
  ext z
  rw [LinearEquiv.pow_apply]
  have hm : ⇑(T.fullTurn a b) = ⇑(pairAction a b T.monodromy) := funext (T.fullTurn_eq a b)
  rw [hm,← Module.End.pow_apply,← map_pow,T.monodromy_pow hs h,map_one]
  rfl

end Crossing

end LeanK6.ColoredSpheres.Braid

