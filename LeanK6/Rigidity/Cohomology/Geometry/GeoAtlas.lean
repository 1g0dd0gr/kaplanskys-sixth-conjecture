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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoSheet
public import LeanK6.Rigidity.Cohomology.Atlas.Bridges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Local inverse to the unordered quotient on each sheet. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}

open Filter

abbrev Points (m : ℕ) := Space (⊤ : Subgroup (Perm m))
abbrev q : Conf m → Points m := project ⊤

theorem q_permute (σ : Perm m) (x : Conf m) : q (permute σ x) = q x :=
  ((full m).orbit _ _ |>.mpr ⟨σ,rfl⟩).symm

namespace Sheet

variable {c : Sheet m} {x y : Conf m} {u : Points m}

def U (c : Sheet m) := q '' area c

theorem open_U (c : Sheet m) : IsOpen (U c) :=
  (full m).op _ (open_area c)

theorem cov (u : Points m) : ∃ c : Sheet m, u ∈ U c := by
  obtain ⟨x,rfl⟩ := (full m).onto u
  let y := permute (rank x) x
  have hy : StrictMono (key y) := ranked x
  have hm : Monotone (fun i => (y.val i).re) := by
    intro i j h
    rcases Prod.Lex.le_iff.mp (hy.monotone h) with h|h
    · exact h.le
    · exact h.1.le
  let c : Sheet m := ⟨_,hm⟩
  refine ⟨c,y,of_order (fun _ _ h => h) ?_,q_permute _ _⟩
  intro i j h he
  rcases Prod.Lex.lt_iff.mp (hy h) with h'|h'
  · exact (h'.ne he).elim
  · exact h'.2

theorem injective (hx : x ∈ area c) (hy : y ∈ area c) (h : q x = q y) : x = y := by
  obtain ⟨σ,rfl⟩ := ((full m).orbit _ _).mp h
  rw [show σ = 1 from unique hx hy]
  rfl

open Classical in
def pick (c : Sheet m) (u : Points m) : Conf m :=
  if h : u ∈ U c then h.choose else origin m

theorem picked (hu : u ∈ U c) : pick c u ∈ area c ∧ q (pick c u) = u := by
  rw [pick,dite_eq_left hu]
  exact hu.choose_spec

theorem pick_q (hx : x ∈ area c) : pick c (q x) = x := by
  have h := picked (show q x ∈ U c from ⟨x,hx,rfl⟩)
  exact injective h.1 hx h.2

theorem through {P : Points m → Prop} {x : Conf m} (h : ∀ᶠ y in 𝓝 x, P (q y)) :
    ∀ᶠ u in 𝓝 (q x), P u :=
  Filter.mem_of_superset ((full m).op.image_mem_nhds (x:=x) (s:={y | P (q y)}) h)
    (by rintro _ ⟨z,hz,rfl⟩;exact hz)

theorem pick_cont (hu : u ∈ U c) : ContinuousAt (pick c) u := by
  obtain ⟨x,hx,rfl⟩ := hu
  rw [ContinuousAt,pick_q hx]
  intro s hs
  apply through (P:=fun v => pick c v ∈ s)
  filter_upwards [hs,(open_area _).mem_nhds hx] with y hy hy'
  rwa [pick_q hy']

theorem previous (hx : x ∈ area c) (ij : Fin m × Fin m)
    (hi : ij ∈ inversions (rank x)) : (x.val ij.2).re < (x.val ij.1).re := by
  obtain ⟨h,h'⟩ := (mem_invset _ _).mp hi
  rcases (rank_lt x _ _).mp h' with hr|⟨hr,hi⟩
  · exact hr
  rcases (c.monotone h.le).eq_or_lt with hc|hc
  · exact ((im hx h hc).not_ge hi.le).elim
  · exact ((re hx hc).ne hr.symm).elim

theorem eventually_inc (hx : x ∈ area c) :
    ∀ᶠ y in 𝓝 x, inversions (rank x) ⊆ inversions (rank y) := by
  change ∀ᶠ y in 𝓝 x, ∀ ⦃ij⦄, ij ∈ inversions (rank x) → ij ∈ inversions (rank y)
  apply eventually_all.mpr
  intro ij
  apply eventually_all.mpr
  intro hi
  have cont (i : Fin m) : Continuous (fun z : Conf m => (z.val i).re) :=
    Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)
  filter_upwards [(isOpen_lt (cont ij.2) (cont ij.1)).mem_nhds (previous hx ij hi)] with y hy
  exact (mem_invset _ _).mpr ⟨((mem_invset _ _).mp hi).1,(rank_lt y _ _).mpr (.inl hy)⟩

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
