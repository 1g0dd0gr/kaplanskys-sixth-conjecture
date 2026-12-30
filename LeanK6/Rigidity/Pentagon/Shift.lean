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

public import LeanK6.Rigidity.Pentagon.Matching

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod


local notation "h₃" => (by decide : 2 ≤ 3)
local notation "h₄" => (by decide : 2 ≤ 4)

open Graft
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
    {r : ℕ} [NeZero r] {i : (pieces C T 4).index}
local notation "i'" => RibbonOperators.shiftRows C T 3 i

theorem shifted_hits (hi : hits C T 4 (tally p) i) : hits C T 4 (tally p) i' := by
  obtain ⟨a,b,c,d,e⟩ := i
  change List ι at a b c d e
  obtain ⟨⟨ha,hb,hc,hd,he⟩,hh⟩ := hi
  refine ⟨⟨he,ha,hb,hc,hd⟩,Eq.trans ?_ hh⟩
  change tally (e ++ (a ++ (b ++ (c ++ d)))) = tally (a ++ (b ++ (c ++ (d ++ e))))
  funext t
  simp only [tally_append]
  ac_rfl

theorem size_rotated (j : ℕ) (hj : j ≤ 4) :
    Slots.size (cut C T 4 i') j = Slots.size (cut C T 4 i) (if j = 0 then 4 else j-1) := by
  cases j with
  | zero =>
    obtain ⟨a,b,c,d,e⟩ := i
    change List ι at a b c d e
    change e.length + 0 - 0 = (a.length + (b.length + (c.length + (d.length + e.length)))) -
      (a.length + (b.length + (c.length + (d.length + 0))))
    omega
  | succ j =>
    rw [Slots.size,Slots.size,cut_shift _ _ 3 _ (j+1) (by omega),cut_shift _ _ 3 _ j (by omega),
      ite_eq_right (by omega),Nat.add_sub_cancel,Nat.add_sub_add_left]

def shifted (d : Arrangement (cut C T 4 i) 4 r) : Arrangement (cut C T 4 i') 4 r where
  branch j := d.branch (if j = 0 then 4 else j-1)
  sizes j hj := (d.sizes _ (by split <;> omega)).trans (size_rotated j hj).symm
  ordered j hj := d.ordered _ (by split <;> omega)

end LeanK6.Divisibility.RootForms.Refinement
end
