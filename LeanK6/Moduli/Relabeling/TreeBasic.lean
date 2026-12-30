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

public import LeanK6.Moduli.MarkedSpheres.Lines

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open Moduli Finset
open scoped Classical

variable {m : ℕ} (σ : Equiv.Perm (Fin m))

def cluster : Equiv.Perm (Cluster m) := σ.finsetCongr

theorem cluster_map (S : Cluster m) : cluster σ S = S.map σ.toEmbedding := rfl

theorem cluster_symm_eq : (cluster σ).symm = cluster σ.symm := rfl

@[simp] theorem cluster_symm (S : Cluster m) : cluster σ.symm (cluster σ S) = S :=
  (cluster σ).symm_apply_apply S

@[simp] theorem cluster_apply_symm (S : Cluster m) : cluster σ (cluster σ.symm S) = S :=
  (cluster σ).apply_symm_apply S

theorem mem_cluster (i : Fin m) (S : Cluster m) :
    i ∈ cluster σ S ↔ σ.symm i ∈ S := mem_map_equiv

@[simp] theorem mem_cluster_apply (i : Fin m) (S : Cluster m) :
    σ i ∈ cluster σ S ↔ i ∈ S := by rw [mem_cluster,Equiv.symm_apply_apply]

@[simp] theorem cluster_subset (S U : Cluster m) :
    cluster σ S ⊆ cluster σ U ↔ S ⊆ U := map_subset_map

@[simp] theorem cluster_ssubset (S U : Cluster m) :
    cluster σ S ⊂ cluster σ U ↔ S ⊂ U := map_ssubset_map

@[simp] theorem cluster_univ : cluster σ univ = univ := map_univ_equiv σ

@[simp] theorem cluster_eq_univ (S : Cluster m) : cluster σ S = univ ↔ S = univ := by
  exact ⟨fun h => (cluster σ).injective (h.trans (cluster_univ σ).symm),
    fun h => h ▸ cluster_univ σ⟩

@[simp] theorem cluster_card (S : Cluster m) : (cluster σ S).card = S.card := card_map _

def cut : Equiv.Perm (Cut m) :=
  (cluster σ).subtypeEquiv (fun S => by simp only [ne_eq,cluster_eq_univ,cluster_card])

theorem cut_val (D : Cut m) : (cut σ D).val = cluster σ D.val := rfl

theorem cut_map (D : Cut m) : (cut σ D).val = D.val.map σ.toEmbedding := rfl

theorem cut_symm_eq : (cut σ).symm = cut σ.symm := rfl

@[simp] theorem cut_symm (D : Cut m) : cut σ.symm (cut σ D) = D :=
  (cut σ).symm_apply_apply D

@[simp] theorem cut_apply_symm (D : Cut m) : cut σ (cut σ.symm D) = D :=
  (cut σ).apply_symm_apply D

def mark : Equiv.Perm (Option (Fin m)) := σ.optionCongr

@[simp] theorem mark_none : mark σ none = none := rfl

@[simp] theorem mark_some (i : Fin m) : mark σ (some i) = some (σ i) := rfl

theorem mark_symm_eq : (mark σ).symm = mark σ.symm := rfl

@[simp] theorem mark_symm (i : Option (Fin m)) : mark σ.symm (mark σ i) = i :=
  (mark σ).symm_apply_apply i

@[simp] theorem mark_apply_symm (i : Option (Fin m)) : mark σ (mark σ.symm i) = i :=
  (mark σ).apply_symm_apply i

def idx : Equiv.Perm (Index m) := Equiv.sumCongr (mark σ) (cut σ)

@[simp] theorem idx_inl (i : Option (Fin m)) : idx σ (.inl i) = .inl (mark σ i) := rfl

@[simp] theorem idx_inr (D : Cut m) : idx σ (.inr D) = .inr (cut σ D) := rfl

theorem idx_symm_eq : (idx σ).symm = idx σ.symm := rfl

@[simp] theorem idx_symm (i : Index m) : idx σ.symm (idx σ i) = i :=
  (idx σ).symm_apply_apply i

@[simp] theorem idx_apply_symm (i : Index m) : idx σ (idx σ.symm i) = i :=
  (idx σ).apply_symm_apply i

def dist (A : Distance m) : Distance m :=
  ⟨σ A.a,σ A.b,σ.injective.ne A.ne⟩

@[simp] theorem dist_a (A : Distance m) : (dist σ A).a = σ A.a := rfl

@[simp] theorem dist_b (A : Distance m) : (dist σ A).b = σ A.b := rfl

@[simp] theorem dist_symm (A : Distance m) : dist σ.symm (dist σ A) = A := by
  cases A
  simp [dist]

@[simp] theorem dist_apply_symm (A : Distance m) : dist σ (dist σ.symm A) = A :=
  dist_symm σ.symm A

def tree (T : Tree m) : Tree m where
  vertices := T.vertices.map (cluster σ).toEmbedding
  point S i := T.point (cluster σ.symm S) (σ.symm i)
  stable S h := by
    have a : cluster σ.symm S ∈ T.vertices := mem_map_equiv.mp h
    obtain ⟨i,hi,j,hj,k⟩ := T.stable _ a
    refine ⟨σ i,(mem_cluster σ.symm i S).mp hi,σ j,(mem_cluster σ.symm j S).mp hj,?_⟩
    simpa only [Equiv.symm_apply_apply] using k
  separates i j h := by
    obtain ⟨S,a,b,c,e⟩ := T.separates _ _ (σ.symm.injective.ne h)
    refine ⟨cluster σ S,mem_map.mpr ⟨_,a,rfl⟩,(mem_cluster σ i S).mpr b,
      (mem_cluster σ j S).mpr c,?_⟩
    rwa [cluster_symm]
  nested hS hU _ hi hj := by
    have k := T.nested (mem_map_equiv.mp hS) (mem_map_equiv.mp hU)
      ((mem_cluster_apply σ.symm _ _).mpr hi) ((mem_cluster_apply σ.symm _ _).mpr hj)
    exact k.imp (cluster_subset σ.symm _ _).mp (cluster_subset σ.symm _ _).mp
  constant hS hU g _ _ hi hj :=
    T.constant (mem_map_equiv.mp hS) (mem_map_equiv.mp hU) ((cluster_ssubset σ.symm _ _).mpr g)
      ((mem_cluster_apply σ.symm _ _).mpr hi) ((mem_cluster_apply σ.symm _ _).mpr hj)

theorem mem_tree (T : Tree m) (S : Cluster m) :
    S ∈ (tree σ T).vertices ↔ cluster σ.symm S ∈ T.vertices := mem_map_equiv

@[simp] theorem cluster_mem (T : Tree m) (S : Cluster m) :
    cluster σ S ∈ (tree σ T).vertices ↔ S ∈ T.vertices := by
  rw [mem_tree,cluster_symm]

@[simp] theorem cut_mem (T : Tree m) (D : Cut m) :
    (cut σ D).val ∈ (tree σ T).vertices ↔ D.val ∈ T.vertices := cluster_mem σ T D.val

@[simp] theorem tree_point (T : Tree m) (S : Cluster m) (i : Fin m) :
    (tree σ T).point (cluster σ S) (σ i) = T.point S i := by
  change T.point (cluster σ.symm (cluster σ S)) (σ.symm (σ i)) = _
  rw [cluster_symm,Equiv.symm_apply_apply]

variable {T : Tree m}

def vertex (V : T.Vertex) : (tree σ T).Vertex :=
  ⟨cluster σ V.val,(cluster_mem σ T V.val).mpr V.property⟩

theorem vertex_val (V : T.Vertex) : (vertex σ V).val = cluster σ V.val := rfl

def node (V : T.Node) : (tree σ T).Node :=
  ⟨vertex σ V.val,fun e => V.property ((cluster_eq_univ σ _).mp e)⟩

theorem node_val (V : T.Node) : (node σ V).val = vertex σ V.val := rfl

theorem cut_node (N : T.Node) : cut σ (Tree.cut N) = Tree.cut (node σ N) := rfl

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
