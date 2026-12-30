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

public import LeanK6.Moduli.RootStacks.Rotations.TurnFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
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
open CategoryTheory Orbifold RootSpace Moduli.RootCurve
open scoped CategoryTheory.Prod
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable {C D : Tree 3}

variable [NeZero r]
variable {x : Frame C r ℂ} {y : Frame D r ℂ} {p q : Stable 3 r}
variable {h : p ∈ C.vicinity} {d : q ∈ D.vicinity}
variable (f : standard h ⟶ x.curve) (g : standard d ⟶ y.curve)

def cmp : standard (vicinity h) ⟶ (turn x).curve where
  eq := by
    change (flipBase x.base).curve = forget (mirror p)
    rw [flip_complex,mirror_base,show x.base.curve = forget p from f.eq]
  scale k := (adjustRoot h k : ℂ) * f.scale (pick k)
  ne k := mul_ne_zero (Units.ne_zero _) (f.ne _)
  linear k := by
    change 1 * _ = changeAt h₃ (flipTree C) (flipTree C) (forget (mirror p)) k *
      ((turn x).coeff k : ℂ)
    rw [change_self h₃ _ (mem_locus.mpr (vicinity h)),one_mul,one_mul,mul_pow,coeff_power f,
      ← Units.val_pow_eq_pow_val,adjust_power h x.base f.eq.symm]
    exact (Units.val_mul _ _).symm
  sections k := by
    change _ * x.sectionVal (pick k) = localRoot _ _ _
    have e : f.scale (pick k) * x.sectionVal (pick k) = localRoot C p (pick k) := f.sections _
    rw [mul_assoc,e,adjusts]

theorem cmp_natural (a : Frame.Transport x y) {v : Gauge 3 r} (e : rotate v q = p)
    (u : lift h₃ h d v e ≫ g = f ≫ a.complex) :
    lift h₃ (vicinity h) (vicinity d) (turnGauge r v) (mirror_eq e) ≫ cmp g =
      cmp f ≫ (send a).complex := by
  apply RootCurve.Arrow.ext
  intro k
  change Sew.scale h₃ (flipTree C) (flipTree D) (mirror p) (turnGauge r v) k *
    ((adjustRoot d k : ℂ) * g.scale (pick k)) =
      ((adjustRoot h k : ℂ) * f.scale (pick k)) * (a.scale (pick k) : ℂ)
  rw [← mul_assoc,scale_adjust h d e,mul_assoc,compatible (v:=a) u,mul_assoc]

variable {b c : Room 3 r}

theorem room_mem (b : Room 3 r) : (turnover b.label).proj ∈ (flipTree b.base.tree).vicinity := by
  rw [turnover_proj]
  exact vicinity (belongs_base b)

def room (b : Room 3 r) : Room 3 r where
  base := object b.base
  label := turnover b.label
  key := flipTree b.base.tree
  mem := room_mem b
  iso := eqToHom (standard_eq (turnover_proj _)) ≫ cmp (aligned b)

theorem room_scale (b : Room 3 r) (k : Index 3) :
    (room b).iso.scale k = (cmp (aligned b)).scale k := by
  let e := standard_eq (turnover_proj b.label) (hp:=room_mem b) (hq:=vicinity (belongs_base b))
  change (eqToHom e).scale k * _ = _
  rw [eq_scale,one_mul]

def enter (a : Room.From b c) : Room.From (room b) (room c) :=
  ⟨turnFour r a.val,(turnover_act a.val c.label).symm.trans (congrArg turnover a.property)⟩

theorem exchange_scale (a : Room.From b c) (k : Index 3) :
    (Room.exchange (enter a)).scale k =
      Sew.scale h₃ (flipTree b.base.tree) (flipTree c.base.tree)
      (mirror b.label.proj) (turnGauge r (turns 3 r a.val)) k := by
  change Sew.scale h₃ (flipTree b.base.tree) (flipTree c.base.tree)
    (turnover b.label).proj (turns 3 r (turnFour r a.val)) k = _
  rw [turnover_proj,turnGauge_turns]

theorem exchange_square (a : Room.From b c) :
    Room.exchange (enter a) ≫ (room c).iso = (room b).iso ≫ arrow (Room.transfer a) := by
  have e := cmp_natural (aligned b) (aligned c) (transport (Room.transfer a))
    (Room.projects a) (aligned_square a)
  apply RootCurve.Arrow.ext
  intro k
  change (Room.exchange (enter a)).scale k * (room c).iso.scale k =
    (room b).iso.scale k * (arrow (Room.transfer a)).scale k
  rw [exchange_scale,room_scale,room_scale]
  exact congrArg (fun z => z.scale k) e

theorem transfer (a : Room.From b c) : arrow (Room.transfer a) = Room.transfer (enter a) := by
  symm
  refine (congrArg (fun u => Groupoid.inv (room b).iso ≫ u) (exchange_square a)).trans ?_
  rw [Groupoid.inv_eq_inv]
  exact IsIso.inv_hom_id_assoc _ _

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
