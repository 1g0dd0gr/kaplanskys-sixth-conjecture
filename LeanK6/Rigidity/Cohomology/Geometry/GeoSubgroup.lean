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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoTrack
public import LeanK6.Rigidity.Cohomology.Geometry.GeoOrbit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The fundamental group of the colored configuration space identifies with the subgroup
of loops in the unordered configuration space whose endpoint permutation lies in the
specified group.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open LeanK6.PeriodMaps.Atlas.PathClasses

theorem push_injective {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {q : Y → X} (cov : IsCoveringMap q) (x : Y) :
    Function.Injective (push cov.continuous x) := by
  intro g h eq
  apply CategoryTheory.End.ext
  exact cov.injective_path_homotopic_map x x (congrArg unpack eq)

variable {m : ℕ} (H : Subgroup (Perm m)) (x : Conf m)

abbrev GroupAt := FundamentalGroup (Space H) (project H x)

def erase : GroupAt H x →* GroupAt ⊤ x := push (forget_cont H) (project H x)

theorem erase_project (g : FundamentalGroup (Conf m) x) :
    erase H x (push (action H).cont x g) = push (full m).cont x g := by
  obtain ⟨p,rfl⟩ := onto g
  rfl

theorem erase_track (g : GroupAt H x) :
    (full m).track x (erase H x g) = ((action H).track x g).val := by
  obtain ⟨p,rfl⟩ := onto g
  obtain ⟨u,hu⟩ := (action H).ends_endpoint x p
  exact (full m).endpoint_eq x (p.map (forget_cont H)) _
    ⟨u,fun t => congrArg (forget H) (hu t)⟩

theorem erase_injective : Function.Injective (erase H x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have he : g ∈ ((action H).track x).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    rw [← erase_track H x,hg,map_one]
    rfl
  rw [Deck.track_kernel] at he
  obtain ⟨u,rfl⟩ := he
  rw [erase_project] at hg
  have hu : u = 1 := (injective_iff_map_eq_one _).mp
    (push_injective (cover ⊤) x) u hg
  rw [hu,map_one]

theorem erase_range : (erase H x).range = H.comap ((full m).track x) := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    rw [Subgroup.mem_comap,erase_track]
    exact Subtype.property _
  · intro hg
    obtain ⟨a,ha⟩ := (action H).track_onto x ⟨_,hg⟩
    have he : g * (erase H x a)⁻¹ ∈ ((full m).track x).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,erase_track,ha]
      exact mul_inv_cancel _
    rw [Deck.track_kernel] at he
    obtain ⟨b,hb⟩ := he
    exact ⟨push (action H).cont x b * a,by
      rw [map_mul,erase_project,hb,inv_mul_cancel_right]⟩

def subgroup : GroupAt H x ≃* H.comap ((full m).track x) :=
  (MulEquiv.ofBijective (erase H x).rangeRestrict
    ⟨fun _ _ h => erase_injective H x (congrArg Subtype.val h),
      (erase H x).rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr (erase_range H x))

theorem subgroup_val (g : GroupAt H x) : (subgroup H x g).val = erase H x g := rfl

end LeanK6.PeriodMaps.Sphere.Geo
