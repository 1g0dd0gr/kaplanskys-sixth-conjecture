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

public import LeanK6.Rigidity.PeripheralLoops.Strips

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



namespace Plane
open Paths

variable {x y z : P} {b : Bool}

theorem lower (h : x ∉ sheet false) : x ∈ sheet true := by
  obtain ⟨k,hk⟩ := cover x
  cases k
  · contradiction
  exact hk

def anchor (x : P) : atPoint center ⟶ atPoint x :=
  if h : x ∈ sheet false then reach h else reach (lower h)

theorem anchor_center : anchor center = 𝟙 (atPoint center) := by
  rw [anchor,dite_eq_left (centered false),reach_center]

def change (h : x ∈ sheet b) : Loops := anchor x ≫ Groupoid.inv (reach h)

theorem change_along (h : x ∈ sheet b) : change h ≫ reach h = anchor x := by
  rw [change,Category.assoc,Groupoid.inv_comp,Category.comp_id]

theorem change_mem (A : Subgroup Loops) (hl : ∀ b, loop b ∈ A) (h : x ∈ sheet b) :
    change h ∈ A := by
  cases b
  · rw [change,anchor,dite_eq_left h,Groupoid.comp_inv]
    exact A.one_mem
  by_cases e : x ∈ sheet false
  · rw [change,anchor,dite_eq_left e]
    exact switch_mem A hl (both.mp ⟨e,h⟩)
  rw [change,anchor,dite_eq_right e,Groupoid.comp_inv]
  exact A.one_mem

def normalize (p : atPoint x ⟶ atPoint y) : Loops :=
  anchor x ≫ p ≫ Groupoid.inv (anchor y)

theorem normalize_id (x : P) : normalize (𝟙 (atPoint x)) = 1 := by
  rw [normalize,Category.id_comp,Groupoid.comp_inv]
  rfl

theorem normalize_comp (p : atPoint x ⟶ atPoint y) (q : atPoint y ⟶ atPoint z) :
    normalize (p ≫ q) = normalize p * normalize q := by
  change _ = normalize p ≫ normalize q
  simp only [normalize,Category.assoc,Groupoid.inv_eq_inv,IsIso.inv_hom_id_assoc]

theorem normalize_walk (p : Path x y) (h : ∀ t, p t ∈ sheet b) (hx : x ∈ sheet b)
    (hy : y ∈ sheet b) : normalize (walk p) = change hx * (change hy)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  change normalize (walk p) ≫ change hy = change hx
  apply (cancel_mono (reach hy)).mp
  rw [Category.assoc,change_along,normalize,Category.assoc,Category.assoc,
    Groupoid.inv_comp,Category.comp_id,← along p h hx hy,← Category.assoc,change_along]

theorem all (A : Subgroup Loops) (h : ∀ b, loop b ∈ A) (p : Loops) : p ∈ A := by
  have e : normalize p ∈ A := subdivide sheet open_sheet cover (fun {_ _} q => normalize q ∈ A)
    (fun x => by rw [normalize_id]; exact A.one_mem)
    (fun a b ha hb => by rw [normalize_comp];exact A.mul_mem ha hb)
    (fun b {x y} q hq => by
      have l : x ∈ sheet b := q.source ▸ hq 0
      have u : y ∈ sheet b := q.target ▸ hq 1
      rw [normalize_walk q hq l u]
      exact A.mul_mem (change_mem A h l) (A.inv_mem (change_mem A h u)))
    p
  rwa [normalize,anchor_center,Category.id_comp,Groupoid.inv_eq_inv,IsIso.inv_id,Category.comp_id] at e

theorem generated : Subgroup.closure (Set.range loop) = ⊤ := by
  rw [eq_top_iff]
  exact fun p _ => all (Subgroup.closure (Set.range loop)) (fun b => Subgroup.subset_closure (Set.mem_range_self b)) p

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
