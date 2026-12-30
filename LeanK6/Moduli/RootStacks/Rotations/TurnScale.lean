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

public import LeanK6.Moduli.RootStacks.Rotations.TurnWeights

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open RootForms.Refinement
variable {C D : Tree 3} [NeZero r] {x y : Stable 3 r} {p q : ArrayAt 3 ℂˣ}
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable {g : Gauge 3 r}

theorem mirror_rotate (g : Gauge 3 r) (x : Stable 3 r) :
    mirror (rotate g x) = rotate (turnGauge r g) (mirror x) := by
  obtain ⟨g,rfl⟩ := turns_onto g
  obtain ⟨p,rfl⟩ := labelled_surj x
  rw [turnGauge_turns,rotate_turns,← turnover_proj,← turnover_proj,turnover_act,rotate_turns]

theorem mirror_eq (e : rotate g y = x) : rotate (turnGauge r g) (mirror y) = mirror x := by
  rw [← mirror_rotate,e]

theorem live_scale (h : x ∈ C.vicinity) (j : y ∈ D.vicinity) (e : rotate g y = x)
    {k : Index 3} (l : Live C (pick k)) (d : Live D (pick k)) :
    Sew.scale h₃ (flipTree C) (flipTree D) (mirror x) (turnGauge r g) k * ↑(adjustRoot j k) =
    ↑(adjustRoot h k) * Sew.scale h₃ C D x g (pick k) := by
  obtain ⟨q,u⟩ := has_adapted (RootCurve.around y)
  have u : Total y q := u
  have v : Total x (values g * q) := u.moves e
  have z : values g * q / q = values g := mul_div_cancel_right _ _
  have w : rotateArray (orientation r) (values g * q) / rotateArray (orientation r) q =
      values (turnGauge r g) := by rw [rotate_div,z,values_rotate]
  rw [← v.comparison h (RootCurve.belongs j e) z l d,
    ← Total.comparison v.flips (vicinity h) (vicinity (RootCurve.belongs j e))
      w ((pick_live k).mpr l) ((pick_live k).mpr d),adjust_eq h (v.restricts h),
    adjust_eq j (u.restricts j),correction,correction,← Units.val_mul,← Units.val_mul,
    div_mul_div_cancel,div_mul_div_cancel]

theorem off_nonzero (x : Stable 3 r) {k : Index 3} (l : ¬Live C k) : localRoot C x k ≠ 0 := by
  rcases k with i|P
  · exact (l trivial).elim
  rw [section_off x l]
  exact one_ne_zero

theorem scale_adjust (h : x ∈ C.vicinity) (j : y ∈ D.vicinity) (e : rotate g y = x)
    (k : Index 3) :
    Sew.scale h₃ (flipTree C) (flipTree D) (mirror x) (turnGauge r g) k * ↑(adjustRoot j k) =
    ↑(adjustRoot h k) * Sew.scale h₃ C D x g (pick k) := by
  by_cases b : Live C (pick k) ∧ Live D (pick k)
  · exact live_scale h j e b.1 b.2
  have ne : localRoot D y (pick k) ≠ 0 := by
    intro z
    apply b
    refine ⟨of_not_not fun l => off_nonzero x l ?_,of_not_not fun d => off_nonzero y d z⟩
    rw [← scale_section h₃ h j e,z,mul_zero]
  apply mul_right_cancel₀ ne
  rw [mul_assoc,adjusts j,scale_section h₃ (vicinity h) (vicinity j) (mirror_eq e),
    mul_assoc,scale_section h₃ h j e,adjusts h]

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
