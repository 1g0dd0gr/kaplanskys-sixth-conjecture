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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocConclusion
public import LeanK6.Rigidity.SphereActions.Rim
public import LeanK6.Moduli.MarkedSpheres.Relabel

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

def reverse (S : Cluster m) := S.map Fin.revPerm.toEmbedding

theorem rev_mem (i : Fin m) (S : Cluster m) : i.rev ∈ reverse S ↔ i ∈ S :=
  Finset.mem_map' Fin.revPerm.toEmbedding

theorem mem_rev (i : Fin m) (S : Cluster m) : i ∈ reverse S ↔ i.rev ∈ S := by
  simpa using rev_mem i.rev S

theorem reverse_reverse (S : Cluster m) : reverse (reverse S) = S :=
  Finset.ext fun i => (mem_rev i _).trans (rev_mem i S)

theorem reverse_order {S T : Cluster m} : reverse S ⊆ reverse T ↔ S ⊆ T :=
  Finset.map_subset_map

theorem reverse_top : reverse (univ : Cluster m) = univ := by
  ext i
  rw [mem_rev]
  simp

theorem reverse_top_iff {S : Cluster m} : reverse S = univ ↔ S = univ := by
  refine ⟨fun h => ?_,fun h => h ▸ reverse_top⟩
  rw [← reverse_reverse S,h,reverse_top]

def revCut (S : Cut m) : Cut m :=
  ⟨reverse S.val,mt reverse_top_iff.mp S.property.1,by
    rw [reverse,Finset.card_map];exact S.property.2⟩

def revDist (A : Distance m) : Distance m :=
  ⟨A.a.rev,A.b.rev,Fin.rev_injective.ne A.ne⟩

theorem revDist_rev (A : Distance m) : revDist (revDist A) = A := by
  cases A
  simp [revDist]

def base (q : Curves m) := Curves.permute Fin.revPerm q

theorem coords_base (q : Curves m) (i k j : Fin m) :
    (base q).coords i k j = q.coords i.rev k.rev j.rev := by
  rw [base,Curves.permute_coords]
  rfl

theorem base_clusters (q : Curves m) (S : Cluster m) :
    reverse S ∈ (base q).clusters ↔ S ∈ q.clusters :=
  Curves.permute_clusters Fin.revPerm q S

theorem locus_eq (q : Curves m) (A : Distance m) :
    (revDist A).locus (base q) = reverse (A.locus q) :=
  Curves.permute_support Fin.revPerm q A.a A.b

theorem post_locus (q : Curves m) (A : Distance m) :
    A.locus (base q) = reverse ((revDist A).locus q) := by
  rw [← locus_eq,revDist_rev]

theorem flip_conf [NeZero r] (u : Roots m r) (i j : Fin m) :
    u.flip.confVal j - u.flip.confVal i = -(u.confVal j.rev - u.confVal i.rev) := by
  rcases le_total i j with h|h
  · rw [neg_sub,u.flip.confVal_sub h,u.confVal_sub (Fin.rev_le_rev.mpr h)]
    exact congrArg (· ^ r) (u.symm _ _)
  rw [← neg_sub,u.flip.confVal_sub h,u.confVal_sub (Fin.rev_le_rev.mpr h)]
  exact congrArg (fun z => -(z ^ r)) (u.symm _ _)

theorem mirror_base [NeZero r] (x : Stable m r) :
    forget (mirror x) = base (forget x) := by
  apply Curves.injective
  funext i k j
  rw [coords_base,coords_forget,coords_forget]
  have h : Continuous fun y : Stable m r => Moduli.project (mirror y) i k j :=
    ((LeanK6.PeriodMaps.Spheres.scale _).continuous.comp (power_continuous.comp
      (coord_continuous i k j))).comp mirror_continuous
  have p : Tendsto Roots.toStable (stalk x) (𝓝 x) := tendsto_comap
  refine tendsto_nhds_unique_of_eventuallyEq ((h.tendsto x).comp p)
    (project_tendsto x _ _ _) (Eventually.of_forall ?_)
  intro u
  change Moduli.project (mirror u.toStable) _ _ _ = _
  rw [mirror_open,project_open,OnePoint.coe_eq_coe,Moduli.normalize,Moduli.normalize,flip_conf,flip_conf,
    neg_div_neg_eq]

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
