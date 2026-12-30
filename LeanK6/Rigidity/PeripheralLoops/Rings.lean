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

public import LeanK6.Rigidity.PeripheralLoops.Circle
public import LeanK6.Rigidity.PeripheralLoops.Orbit
public import LeanK6.Rigidity.Boundary.Chamber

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

def marks (r : ℕ) (b : Bool) (s t : I) : Triple := triple b (front r s t) (back r s t)

theorem marks_cont (r : ℕ) (b : Bool) : Continuous (fun p : I × I => marks r b p.1 p.2) := by
  cases b
  · exact (continuous_back r).prodMk ((continuous_front r).prodMk continuous_const)
  exact (continuous_front r).prodMk ((continuous_back r).prodMk continuous_const)

theorem marked (r : ℕ) [NeZero r] (b : Bool) (s t : I) : good r (marks r b s t) := by
  constructor
  · cases b <;> simp [marks,triple,front_pow,back_pow]
  intro e
  have h := congrArg (fun q : Triple => q.2.2) e
  cases b <;> exact one_ne_zero h

def point (r : ℕ) [NeZero r] (b : Bool) : C(I × I, Stable 3 r) where
  toFun p := stableOf (marked r b p.1 p.2)
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : I × I => (stableOf (marked r b p.1 p.2)).val)
    simp_rw [stableOf_val]
    exact continuous_iff_continuousAt.mpr fun p =>
      (ratios_continuousAt (marked r b p.1 p.2)).comp
        (f:=fun z : I × I => marks r b z.1 z.2) (marks_cont r b).continuousAt

variable (r : ℕ) [NeZero r] (b : Bool)

theorem point_val (s t : I) :
    (point r b (s,t)).val = ratios (marks r b s t) := stableOf_val (marked r b s t)

def half (b : Bool) (s : I) : I :=
  let z : I := ⟨(s:ℝ)/2,by constructor <;> linarith [s.property.1,s.property.2]⟩
  if b then unitInterval.symm z else z

def corner : Labelled 3 r := RealLift.segment r (if b then 1 else 0)

theorem start (s : I) : point r b (s,0) = (RealLift.segment r (half b s)).proj := by
  change _ = (lifted (edge r (half b s))).proj
  rw [lifted_proj]
  apply Subtype.ext
  rw [point_val,edge_arc,marks,front,lift_start,mul_one,back_start,arc]
  cases b <;> simp [triple,half]

theorem central (t : I) : point r b (0,t) = (corner r b).proj := by
  have h : point r b (0,t) = point r b (0,0) := by
    apply Subtype.ext
    rw [point_val,point_val]
    simp [marks,front,back,circle,root_zero]
  have k : half b 0 = if b then 1 else 0 := by
    cases b <;> apply Subtype.ext <;> simp [half]
  rw [h,start,k]
  rfl

theorem close (s : I) : rotate (gaugeAt r b) (point r b (s,0)) = point r b (s,1) := by
  apply Subtype.ext
  change move _ (point _ _ _).val = _
  rw [point_val,point_val,marks,marks,front_end,back_end,turn_triple]

def contraction : RootForms.Collar.Square (corner r b).proj (gaugeAt r b) where
  point := point r b
  zero := central r b
  ends := close r b

theorem punctured : (contraction r b).Punctured := by
  intro s hs t
  apply regular (marked r b s t)
  · cases b
    · exact back_nonzero _ _
    exact front_nonzero hs _
  · cases b
    · exact front_nonzero hs _
    exact back_nonzero _ _
  cases b <;> exact one_ne_zero

theorem projected (s t : I) :
    coordinate ((contraction r b).point (s,t)) =
      ((if b then 1-circle s t else circle s t : ℂ) : OnePoint ℂ) := by
  change coordinate (point r b (s,t)) = _
  cases b
  · rw [value (w:=back r s t) (y:=front r s t) (point_val r false s t).symm,
      back_pow,sub_sub_cancel]
    rfl
  rw [value (w:=front r s t) (y:=back r s t) (point_val r true s t).symm,front_pow]
  rfl

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
