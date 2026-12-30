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

public import LeanK6.Moduli.MarkedSpheres.Gerbe
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchFace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory
open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.PeriodMaps.Canonical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r]

theorem relabel_project (c : Disk m) (x : Stable m r) :
    project (c • x) = fun i k j => project x ((positions m c)⁻¹ i)
      ((positions m c)⁻¹ k) ((positions m c)⁻¹ j) := by
  funext i k j
  have h : Continuous fun y : Stable m r => project (c • y) i k j :=
    ((scale _).continuous.comp (power_continuous.comp
      (coord_continuous i k j))).comp (continuous_const_smul c)
  have p : Tendsto Roots.toStable (stalk x) (𝓝 x) := tendsto_comap
  refine tendsto_nhds_unique_of_eventuallyEq ((h.tendsto x).comp p)
    (project_tendsto x _ _ _) (Eventually.of_forall ?_)
  intro u
  change project (c • u.toStable) _ _ _ = _
  rw [← Roots.smul_stable,project_open,OnePoint.coe_eq_coe,normalize,normalize]
  exact congrArg₂ (· / ·) (Roots.conf_smul c u i k) (Roots.conf_smul c u i j)

theorem relabel (c : Disk m) (x : Stable m r) :
    forget (c • x) = Curves.permute (positions m c) (forget x) := by
  apply Curves.injective
  rw [coords_forget,Curves.permute_coords,coords_forget,relabel_project]
  rfl

theorem relabel_marking (c : Disk m) (p : Labelled m r) :
    forget (c • p).proj = Curves.permute (positions m c) (forget p.proj) := by
  rw [Labelled.smul_proj,relabel]

namespace Curves

omit [NeZero r] in
theorem has_vertex (q : Curves m) (S : Cluster m) :
    S ∈ q.clusters ↔ ∃ i j, i ≠ j ∧ support q.coords i j = S := by
  obtain ⟨C,rfl⟩ : ∃ C : Tree m, C.classOf = q := Quotient.exists_rep _
  constructor
  · intro h
    obtain ⟨i,j,f⟩ := C.at_vertex h
    exact ⟨i,j,f.ne,f.domain⟩
  rintro ⟨i,j,h,rfl⟩
  change support C.coord i j ∈ C.vertices
  rw [(C.fork h).domain]
  exact (C.fork h).vertex

omit [NeZero r] in
theorem permute_support (σ : Equiv.Perm (Fin m)) (q : Curves m) (i j : Fin m) :
    support (permute σ q).coords (σ i) (σ j) =
      (support q.coords i j).map σ.toEmbedding := by
  ext k
  obtain ⟨k,rfl⟩ := σ.surjective k
  rw [mem_support,permute_coords]
  simp [mem_support]

omit [NeZero r] in
theorem permute_clusters (σ : Equiv.Perm (Fin m)) (q : Curves m) (S : Cluster m) :
    S.map σ.toEmbedding ∈ (permute σ q).clusters ↔ S ∈ q.clusters := by
  rw [has_vertex,has_vertex]
  constructor
  · rintro ⟨i,j,h,k⟩
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [permute_support] at k
    exact ⟨i,j,fun e => h (congrArg _ e),Finset.map_injective _ k⟩
  rintro ⟨i,j,h,k⟩
  exact ⟨σ i,σ j,σ.injective.ne h,by rw [permute_support,k]⟩

end Curves

end LeanK6.Divisibility.Moduli
end
