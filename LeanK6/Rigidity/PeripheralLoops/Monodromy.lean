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

public import LeanK6.Rigidity.PeripheralLoops.Based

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

variable (r : ℕ) [NeZero r]

local notation "hm" => Nat.le_succ 2

def unframed : Plane.Loops →* GroupAt r :=
  (FreeGroup.lift (gamma r)).comp Plane.free.symm.toMonoidHom

theorem circuit_read (b : Bool) :
    unframed r (Plane.circuit b) = gamma r b := by
  rw [← Plane.free_of,unframed,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]

theorem outer_read :
    root_loops hm (corner r false) (unframed r Plane.outer) =
      fourGroup r (Four.infinity r 1) := by
  have h : (Four.zero r * Four.one r)⁻¹ = Four.infinity r 1 := by
    apply Prod.ext <;> simp [Four.zero,Four.one,Four.infinity]
  rw [Plane.outer_eq,map_inv,map_mul,circuit_read,circuit_read,map_inv,
    map_mul,gamma_read,gamma_read,code,code,ite_eq_left rfl,ite_eq_right (by decide)]
  rw [← map_mul,← map_inv,h]

theorem kills : Plane.relations r ≤ (unframed r).ker := by
  obtain ⟨hz,ho,hi⟩ := Four.peripheral_powers r 1
  apply Subgroup.normalClosure_le_normal
  intro x hx
  change unframed r x = 1
  apply (root_loops hm (corner r false)).injective
  rw [map_one]
  simp only [Plane.powers,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl
  · rw [map_pow,circuit_read,map_pow,gamma_read,code,ite_eq_right (by decide),← map_pow,hz,map_one]
  · rw [map_pow,circuit_read,map_pow,gamma_read,code,ite_eq_left rfl,← map_pow,ho,map_one]
  rw [map_pow,map_pow,outer_read,← map_pow,hi,map_one]

def orbifold : (Plane.Loops ⧸ Plane.relations r) →* GroupAt r :=
  QuotientGroup.lift _ (unframed r) (kills r)

theorem orbifold_circuit (b : Bool) : orbifold r (Plane.triangle r (PresentedGroup.of b)) =
    gamma r b := by
  rw [Plane.triangle_of]
  exact circuit_read r b

theorem mark_power (i : Fin 4) : gammaMark r i ^ r = 1 := by
  apply (root_loops hm (corner r false)).injective
  rw [map_pow,mark_read,← map_pow,Four.rotation_power,map_one,map_one]

theorem mark_central (i : Fin 4) (g : GroupAt r) : Commute (gammaMark r i) g := by
  show gammaMark r i * g = g * gammaMark r i
  apply (root_loops hm (corner r false)).injective
  rw [map_mul,map_mul,mark_read,four_rotation]
  exact fourTurn_commute _ _ _

theorem frames_exist : ∃ f : Four.Frames r 4 →* GroupAt r, ∀ i, f (Four.turn r i) = gammaMark r i :=
  exists_frames r (gammaMark r) (mark_power r) (fun i j => mark_central r i (gammaMark r j))

def frames : Four.Frames r 4 →* GroupAt r := (frames_exist r).choose

theorem frames_turn (i : Fin 4) : frames r (Four.turn r i) = gammaMark r i :=
  (frames_exist r).choose_spec i

theorem frames_central (t : Four.Frames r 4) (g : GroupAt r) : g * frames r t = frames r t * g := by
  have le : ⊤ ≤ (Subgroup.center (GroupAt r)).comap (frames r) := by
    rw [← Four.turns_generate r 4,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    change frames r (Four.turn r i) ∈ Subgroup.center _
    rw [frames_turn,Subgroup.mem_center_iff]
    exact fun a => (mark_central r i a).symm
  exact Subgroup.mem_center_iff.mp
    (show frames r t ∈ Subgroup.center _ from le (Subgroup.mem_top t)) g

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
