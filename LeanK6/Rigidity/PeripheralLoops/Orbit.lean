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

public import LeanK6.Rigidity.PeripheralLoops.Coordinate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

open RootForms.Collar RealLift PowerSumCurve
variable {r : ℕ} [NeZero r]

def triple (b : Bool) (u v : ℂ) : Triple := if b then (u,v,1) else (v,u,1)

def code (r : ℕ) [NeZero r] (b : Bool) : Twisted 3 r :=
  fourGroup r (if b then Four.one r else Four.zero r)

def gaugeAt (r : ℕ) [NeZero r] (b : Bool) : Gauge 3 r := turns 3 r (code r b)

theorem acted {v w : Triple} {g : Twisted 3 r}
    (h : ∀ i j, i ≠ j → pt v i j = (Moduli.phase r i j g).val.val * pt w i j) :
    move (turns 3 r g) (ratios w) = ratios v := by
  funext i j k
  change scale ((Moduli.phase r i j g).val / (Moduli.phase r i k g).val)
    (ratios w i j k) = _
  unfold ratios
  split_ifs with e f
  · rw [scale_coe,mul_zero]
  · subst k
    rw [div_self',scale_one]
  · rw [h i j (fun e₁ => e (Or.inl e₁)),h i k (fun e₁ => e (Or.inr e₁))]
    by_cases hk : pt w i k = 0
    · simp [hk,quot]
    rw [quot_of_ne hk,quot_of_ne (mul_ne_zero (Moduli.phase r i k g).val.ne_zero hk),
      scale_coe,Units.val_div_eq_div_val,mul_div_mul_comm]

theorem pair_value (r : ℕ) [NeZero r] (b : Bool) {i j : Fin 3} (h : i ≠ j) :
    Moduli.phase r i j (code r b) =
      if (if b then i ≠ 2 ∧ j ≠ 2 else i ≠ 0 ∧ j ≠ 0) then Moduli.generator r else 1 := by
  cases b
  · rw [code,ite_eq_right (by decide),four_zero,map_mul,map_mul,map_inv,map_inv,
      edge_geo (by omega) (by omega) h,edge_geo (by omega) (by omega) h,
      edge_geo (by omega) (by omega) h]
    simp only [ite_eq_right (by decide : false ≠ true)]
    split_ifs <;> first | omega | simp
  · rw [code,ite_eq_left rfl,four_one,map_mul,map_mul,map_inv,map_inv,
      edge_geo (by omega) (by omega) h,edge_geo (by omega) (by omega) h,
      edge_geo (by omega) (by omega) h]
    simp only
    split_ifs <;> first | omega | simp

theorem turn_triple (r : ℕ) [NeZero r] (b : Bool) (u v : ℂ) :
    move (gaugeAt r b) (ratios (triple b u v)) =
      ratios (triple b ((Moduli.generator r).val.val * u) v) := by
  apply acted
  intro i j e
  rw [pair_value r b e,pt,pt,ite_eq_right e,ite_eq_right e]
  cases b
  · simp only [triple,ite_eq_right (by decide : false ≠ true)]
    split_ifs <;> first | rfl | exact (one_mul _).symm | omega
  simp only [triple]
  split_ifs <;> first | rfl | exact (one_mul _).symm

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
