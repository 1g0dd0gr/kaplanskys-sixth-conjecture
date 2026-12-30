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

public import LeanK6.Rigidity.PeripheralLoops.Monodromy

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

abbrev Product (r : ℕ) := (Plane.Loops ⧸ Plane.relations r) × Four.Frames r 4

def product : Four.Framed r ≃* Product r :=
  MulEquiv.prodCongr (Plane.triangle r) (MulEquiv.refl _)

def basedMap : Product r →* GroupAt r where
  toFun g := orbifold r g.1 * frames r g.2
  map_one' := by rw [Prod.fst_one,Prod.snd_one,map_one,map_one,one_mul]
  map_mul' a b := by
    rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,mul_assoc,
      ← mul_assoc (orbifold r b.1),frames_central r a.2 (orbifold r b.1),mul_assoc,mul_assoc]

def present : Four.Framed r →* Twisted 3 r :=
  (root_loops hm (corner r false)).toMonoidHom.comp
    ((basedMap r).comp (product r).toMonoidHom)

theorem present_eq : present r = (fourGroup r).toMonoidHom := by
  apply MonoidHom.eq_of_eqOn_dense (Four.generate r)
  rintro _ (rfl|rfl|⟨i,rfl⟩)
  · change root_loops hm (corner r false)
      (orbifold r (Plane.triangle r (PresentedGroup.of false)) * frames r 1) = _
    rw [map_one,mul_one,orbifold_circuit,gamma_read]
    rfl
  · change root_loops hm (corner r false)
      (orbifold r (Plane.triangle r (PresentedGroup.of true)) * frames r 1) = _
    rw [map_one,mul_one,orbifold_circuit,gamma_read]
    rfl
  change root_loops hm (corner r false)
    (orbifold r (Plane.triangle r 1) * frames r (Four.turn r i)) = _
  rw [map_one,map_one,one_mul,frames_turn,mark_read]
  rfl

theorem marked_bijective : Function.Bijective (basedMap r) := by
  have h (x : Four.Framed r) : root_loops hm (corner r false) (basedMap r (product r x)) =
      fourGroup r x := DFunLike.congr_fun (present_eq r) x
  constructor
  · intro a b e
    obtain ⟨x,rfl⟩ := (product r).surjective a
    obtain ⟨y,rfl⟩ := (product r).surjective b
    exact congrArg (product r) ((fourGroup r).injective (by rw [← h,← h,e]))
  intro g
  obtain ⟨x,hx⟩ := (fourGroup r).surjective (root_loops hm (corner r false) g)
  exact ⟨product r x,(root_loops hm (corner r false)).injective ((h x).trans hx)⟩

def fundamental : Product r ≃* GroupAt r :=
  MulEquiv.ofBijective (basedMap r) (marked_bijective r)

def presentation : Four.Framed r ≃* Twisted 3 r :=
  ((product r).trans (fundamental r)).trans (root_loops hm (corner r false))

theorem presentation_eq : presentation r = fourGroup r :=
  MulEquiv.ext (fun x => show present r x = (fourGroup r).toMonoidHom x from
    DFunLike.congr_fun (present_eq r) x)

theorem fundamental_zero : fundamental r (QuotientGroup.mk' _ (Plane.circuit false),1) =
    gamma r false := by
  change orbifold r _ * frames r 1 = _
  rw [map_one,mul_one]
  exact circuit_read _ _

theorem fundamental_one : fundamental r (QuotientGroup.mk' _ (Plane.circuit true),1) =
    gamma r true := by
  change orbifold r _ * frames r 1 = _
  rw [map_one,mul_one]
  exact circuit_read _ _

theorem fundamental_mark (i : Fin 4) : fundamental r (1,Four.turn r i) = gammaMark r i := by
  change orbifold r 1 * frames r _ = _
  rw [map_one,one_mul,frames_turn]

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
