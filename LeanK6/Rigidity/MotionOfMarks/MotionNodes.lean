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

public import LeanK6.Rigidity.Cohomology.Sphere.StableGluing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace SphericalChart.StableWitness
variable {J:Type} [Fintype J] {z:J→ℂ→ℂ} (T:ExpansionData z)

structure Gluing : Prop where
  generic : ∀t:ℂ,t≠0→Nonempty (OnePoint ℂ ≃ₜ T.graph t)
  special : T.graph 0 = ⋃ C:T.Component, Set.range (T.centralCopy C)
  meet : ∀{C D:T.Component}, C≠D → ∀a b:OnePoint ℂ,
    T.centralCopy C a=T.centralCopy D b ↔
      (∃ e:T.Parent C.val D.val, a=↑e.childCoeff ∧ b=∞) ∨
      (∃ e:T.Parent D.val C.val, b=↑e.childCoeff ∧ a=∞)
  embed : ∀C:T.Component, Topology.IsEmbedding (T.centralComponent C)
  section_disk : ∃r:ℝ, 0<r ∧ r≤T.radius ∧
    ∃s:J → C(Metric.ball (0:ℂ) r,T.totalGraph), ∀i t,
      (s i t).val=(t.val,fun C:T.Component=>T.componentSection C.property i t.val)

theorem glued (a:3≤(Finset.univ.image (fun i=>T.coeff i 0)).card) : Gluing T :=
  ⟨fun _ nt=>⟨T.graphSmooth a nt⟩,T.central_union a,
    fun n=>T.central_intersection a n,T.centralComponent_embedding,T.total_mark_sections⟩


end SphericalChart.StableWitness

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

def Node (C : Finset J) : Prop :=
  ∃ P Q : T.Component, Q.val = C ∧ P ≠ Q ∧ ∃ u, T.centralCopy P u = T.centralCopy Q ∞

def seams : Finset (Finset J) := Finset.univ.filter T.Node

def contact (C : Finset J) := T.splitDepth C - T.splitDepth (T.parent C)

variable {T} {P C D : Finset J} (gl : SphericalChart.StableWitness.Gluing T)

include gl

theorem seam_iff : C ∈ T.seams ↔ T.Active C ∧ C ≠ Finset.univ := by
  simp only [seams,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨P,Q,rfl,n,u,e⟩
    refine ⟨Q.property,?_⟩
    rcases (gl.meet n u ∞).mp e with ⟨l,_,_⟩|⟨l,h,_⟩
    · exact fun q => l.ssubset.2 (by rw [q]; exact Finset.subset_univ _)
    exact False.elim (OnePoint.infty_ne_coe _ h)
  rintro ⟨a,h⟩
  have l := a.parent_spec h
  let P : T.Component := ⟨T.parent C,l.active⟩
  let Q : T.Component := ⟨C,a⟩
  have n : P ≠ Q := fun e => l.ssubset.2 (congrArg Subtype.val e).subset
  exact ⟨P,Q,rfl,n,↑l.childCoeff,(gl.meet n _ ∞).mpr (Or.inl ⟨l,rfl,rfl⟩)⟩

theorem seam_parent (h : C ∈ T.seams) : T.Parent (T.parent C) C :=
  ((seam_iff gl).mp h).1.parent_spec ((seam_iff gl).mp h).2

theorem contact_positive (h : C ∈ T.seams) : 0 < T.contact C :=
  (seam_parent gl h).edgeLength_pos ((seam_iff gl).mp h).1

theorem contact_levels (h : C ∈ T.seams) : (T.branchLevels C).card = T.contact C :=
  (seam_parent gl h).card_levels ((seam_iff gl).mp h).1

theorem disjoint_or_nested (h : C ∈ T.seams) (g : D ∈ T.seams) :
    Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  obtain ⟨_,k,_,i,rfl⟩ := (seam_iff gl).mp h |>.1
  obtain ⟨_,l,_,j,rfl⟩ := (seam_iff gl).mp g |>.1
  rcases le_total k l with a|a
  · exact (T.hierarchy (i := i) (j := j) a).imp_right Or.inr
  · rcases T.hierarchy (i := j) (j := i) a with a|a
    · exact Or.inl a.symm
    · exact Or.inr (Or.inl a)

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
