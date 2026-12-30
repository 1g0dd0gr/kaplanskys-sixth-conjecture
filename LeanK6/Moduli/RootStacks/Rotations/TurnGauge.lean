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

public import LeanK6.Moduli.RootStacks.Rotations.TurnSection
public import LeanK6.Rigidity.Pentagon.Frame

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

def six (p : ArrayAt 3 M) :=
  (p 0 0,p 1 1,p 2 2,p 0 1,p 0 2,p 1 2)

def moved (p : ArrayAt 3 M) :=
  (p 0 0 * p 1 1 * p 0 1 ^ 2,p 0 0 * p 2 2 * p 0 2 ^ 2,p 0 0,
    p 1 2 / common p,p 0 2 / common p,p 0 1 / common p)

theorem six_motion {g h : Gauge 3 r} (e : six h.val = moved g.val) :
    h.val = motion g.val := by
  simp only [six,moved,Prod.mk.injEq] at e
  obtain ⟨a,b,c,u,v,w⟩ := e
  have hu : h.val 1 0 = g.val 1 2 / common g.val := (h.property 1 0).trans u
  have hv : h.val 2 0 = g.val 0 2 / common g.val := (h.property 2 0).trans v
  have hw : h.val 2 1 = g.val 0 1 / common g.val := (h.property 2 1).trans w
  rw [g.property 1 2] at u
  rw [g.property 0 2] at v
  rw [g.property 0 1] at w
  funext i j
  fin_cases i <;> fin_cases j
  · exact a
  · exact u
  · exact v
  · exact hu
  · exact b
  · exact w
  · exact hv
  · exact hw
  · exact c

variable [NeZero r]

theorem geo_val (r : ℕ) [NeZero r] (a b : ℕ) (i j : Fin 3) :
    (turns 3 r (geo r 3 a b)).val i j = phase r i j (geo r 3 a b) := rfl

set_option maxHeartbeats 740000 in
theorem motion_turns (r : ℕ) [NeZero r] :
    (gauge 3 r).subtype.comp ((turns 3 r).comp (turnFour r)) =
      action.comp ((gauge 3 r).subtype.comp (turns 3 r)) := by
  apply hom_ext
  intro a b hab hb
  change (turns 3 r (turnFour r (geo r 3 a b))).val = motion (turns 3 r (geo r 3 a b)).val
  apply six_motion
  have k : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 3 ∨ a = 0 ∧ b = 2 ∨
      a = 1 ∧ b = 3 ∨ a = 0 ∧ b = 3 := by omega
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp (disch := decide) [six,moved,common,turn_first,turn_second,turn_third,turn_outer,
      turn_left,turn_right,geo_val,diagonal_geo,edge_geo,pow_two]

theorem turn_motion (g : Gauge 3 r) : (turnGauge r g).val = motion g.val := by
  obtain ⟨g,rfl⟩ := turns_onto g
  rw [turnGauge_turns]
  exact DFunLike.congr_fun (motion_turns r) g

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
