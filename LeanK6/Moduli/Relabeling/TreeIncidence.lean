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

public import LeanK6.Moduli.Relabeling.TreeBasic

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

theorem tree_eq {T U : Tree m} (hv : T.vertices = U.vertices)
    (hp : T.point = U.point) : T = U := by
  cases T
  cases U
  cases hv
  cases hp
  rfl

@[simp] theorem tree_symm (T : Tree m) : tree σ.symm (tree σ T) = T := by
  apply tree_eq
  · ext S
    rw [mem_tree,mem_tree,Equiv.symm_symm,cluster_symm]
  funext S i
  change T.point (cluster σ.symm (cluster σ S)) (σ.symm (σ i)) = _
  rw [cluster_symm,Equiv.symm_apply_apply]

@[simp] theorem tree_apply_symm (T : Tree m) : tree σ (tree σ.symm T) = T :=
  tree_symm σ.symm T

def treeEquiv : Equiv.Perm (Tree m) :=
  ⟨tree σ,tree σ.symm,tree_symm σ,tree_apply_symm σ⟩

def vertexEquiv (T : Tree m) : T.Vertex ≃ (tree σ T).Vertex :=
  (cluster σ).subtypeEquiv (fun S => (cluster_mem σ T S).symm)

def nodeEquiv (T : Tree m) : T.Node ≃ (tree σ T).Node :=
  (vertexEquiv σ T).subtypeEquiv (fun V => (not_congr (cluster_eq_univ σ V.val)).symm)

variable {T : Tree m} {S : Cluster m} {i j : Fin m}

theorem vertex_surjective : Function.Surjective (vertex σ (T := T)) :=
  (vertexEquiv σ T).surjective

theorem node_surjective : Function.Surjective (node σ (T := T)) :=
  (nodeEquiv σ T).surjective

theorem strand_eq {D : Cut m} (v : D.val ∈ T.vertices) :
    (cut σ D).strand ((cut_mem σ T D).mpr v) = node σ (D.strand v) := rfl

theorem fork (h : T.Fork S i j) : (tree σ T).Fork (cluster σ S) (σ i) (σ j) :=
  ⟨(cluster_mem σ T S).mpr h.vertex,(mem_cluster_apply σ i S).mpr h.left,
    (mem_cluster_apply σ j S).mpr h.right,by rw [tree_point,tree_point]; exact h.split⟩

theorem fork_back (h : (tree σ T).Fork (cluster σ S) i j) :
    T.Fork S (σ.symm i) (σ.symm j) := by
  have e := fork σ.symm h
  rwa [tree_symm,cluster_symm] at e

theorem fork_iff (T : Tree m) (S : Cluster m) (i j : Fin m) :
    (tree σ T).Fork (cluster σ S) (σ i) (σ j) ↔ T.Fork S i j :=
  ⟨fun h => by simpa only [Equiv.symm_apply_apply] using fork_back σ h,fork σ⟩

@[simp] theorem join_eq (T : Tree m) (i j : Fin m) :
    (tree σ T).join (σ i) (σ j) = cluster σ (T.join i j) := by
  by_cases h : i = j
  · subst j
    simp [Tree.join,cluster_map]
  exact ((tree σ T).fork (σ.injective.ne h)).unique (fork σ (T.fork h))

theorem join_back (T : Tree m) (i j : Fin m) :
    (tree σ T).join i j = cluster σ (T.join (σ.symm i) (σ.symm j)) := by
  rw [← join_eq,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem parent_eq (N : T.Node) :
    (tree σ T).parent (node σ N) = vertex σ (T.parent N) := by
  apply Subtype.ext
  apply Subset.antisymm
  · apply (tree σ T).parent_le
    exact (cluster_ssubset σ _ _).mpr (T.parent_above N)
  have h := (tree σ T).parent_above (node σ N)
  obtain ⟨V,hv⟩ := vertex_surjective σ ((tree σ T).parent (node σ N))
  rw [← hv] at h ⊢
  exact (cluster_subset σ _ _).mpr (T.parent_le N (T := V) ((cluster_ssubset σ _ _).mp h))

theorem top_eq (T : Tree m) (hm : 2 ≤ m) :
    (tree σ T).top hm = vertex σ (T.top hm) := Subtype.ext (cluster_univ σ).symm

theorem leaf_eq (T : Tree m) (hm : 2 ≤ m) (i : Fin m) :
    (tree σ T).leaf hm (σ i) = vertex σ (T.leaf hm i) := by
  apply Subtype.ext
  apply Subset.antisymm
  · apply (tree σ T).leaf_le hm
    exact (mem_cluster_apply σ _ _).mpr (T.mem_leaf hm i)
  have h := (tree σ T).mem_leaf hm (σ i)
  obtain ⟨V,hv⟩ := vertex_surjective σ ((tree σ T).leaf hm (σ i))
  rw [← hv] at h ⊢
  exact (cluster_subset σ _ _).mpr (T.leaf_le hm (V := V) ((mem_cluster_apply σ _ _).mp h))

theorem platform_eq (T : Tree m) (hm : 2 ≤ m) (i : Option (Fin m)) :
    (tree σ T).platform hm (mark σ i) = vertex σ (T.platform hm i) := by
  cases i with
  | none => exact top_eq σ T hm
  | some j => exact leaf_eq σ T hm j

theorem marking_fork (T : Tree m) (hm : 2 ≤ m) (i : Option (Fin m)) :
    (tree σ T).Fork ((tree σ T).platform hm (mark σ i)).val
      (dist σ (T.marking hm i)).a (dist σ (T.marking hm i)).b := by
  rw [platform_eq]
  exact fork σ (Tree.anchors (T.platform hm i))

theorem marking_back (T : Tree m) (hm : 2 ≤ m) (i : Option (Fin m)) :
    T.Fork (T.platform hm i).val
      (dist σ.symm ((tree σ T).marking hm (mark σ i))).a
      (dist σ.symm ((tree σ T).marking hm (mark σ i))).b := by
  have h := Tree.anchors ((tree σ T).platform hm (mark σ i))
  rw [Tree.marking,platform_eq]
  rw [platform_eq] at h
  exact fork_back σ h

theorem marking_join (T : Tree m) (hm : 2 ≤ m) (i : Option (Fin m)) :
    (tree σ T).join (dist σ (T.marking hm i)).a (dist σ (T.marking hm i)).b =
      (tree σ T).join ((tree σ T).marking hm (mark σ i)).a
        ((tree σ T).marking hm (mark σ i)).b :=
  (marking_fork σ T hm i).join_eq.trans (Tree.anchors _).join_eq.symm

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
