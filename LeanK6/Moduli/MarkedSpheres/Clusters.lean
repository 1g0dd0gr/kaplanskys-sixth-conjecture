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

public import LeanK6.Moduli.MarkedSpheres.Clutch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Grafted

variable {t s n a : ℕ} (J : Join t s n a)

def outerSet (S : Cluster t) : Cluster n := univ.filter fun i => J.out i ∈ S
def innerSet (S : Cluster s) : Cluster n := univ.filter fun i => i ∈ run n a s ∧ J.into i ∈ S

variable {J} {C : Tree t} {D : Tree s} {G : Tree n} {i j : Fin n}

@[simp] theorem mem_outerSet {S : Cluster t} : i ∈ outerSet J S ↔ J.out i ∈ S := by
  simp [outerSet]

@[simp] theorem mem_innerSet {S : Cluster s} :
    i ∈ innerSet J S ↔ i ∈ run n a s ∧ J.into i ∈ S := by simp [innerSet]

theorem out_eq (J : Join t s n a) (i : Fin n) :
    J.out i = ⟨a,J.mark⟩ ↔ i ∈ run n a s := by
  rw [Fin.ext_iff,J.out_val,mem_run]
  dsimp
  have := J.one
  split_ifs <;> omega

theorem out_onto (J : Join t s n a) : Function.Surjective J.out := by
  intro i
  have := J.sum
  have := J.one
  have := i.isLt
  by_cases h : i.val ≤ a
  · refine ⟨⟨i.val,by omega⟩,Fin.ext ?_⟩
    rw [J.out_val]
    dsimp
    split_ifs <;> omega
  refine ⟨⟨i.val+(s-1),by omega⟩,Fin.ext ?_⟩
  rw [J.out_val]
  dsimp
  split_ifs <;> omega

theorem into_onto (J : Join t s n a) (i : Fin s) : ∃ k ∈ run n a s, J.into k = i := by
  have := J.sum
  have := J.mark
  have := i.isLt
  let k : Fin n := ⟨a+i.val,by omega⟩
  have hk : k ∈ run n a s := by rw [mem_run]; dsimp [k]; omega
  exact ⟨k,hk,Fin.ext ((J.into_run hk).trans (by dsimp [k]; omega))⟩

theorem outer_order {S T : Cluster t} : outerSet J S ⊆ outerSet J T ↔ S ⊆ T := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := out_onto J i
    exact mem_outerSet.mp (h (mem_outerSet.mpr hi))
  exact fun h _ hi => mem_outerSet.mpr (h (mem_outerSet.mp hi))

theorem inner_order {S T : Cluster s} : innerSet J S ⊆ innerSet J T ↔ S ⊆ T := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := into_onto J i
    exact (mem_innerSet.mp (h (mem_innerSet.mpr ⟨hj,hi⟩))).2
  exact fun h _ hi => mem_innerSet.mpr ((mem_innerSet.mp hi).imp_right (fun v => h v))

theorem inner_outer {S : Cluster s} (h : S.Nonempty) {T : Cluster t} :
    innerSet J S ⊆ outerSet J T ↔ (⟨a,J.mark⟩ : Fin t) ∈ T := by
  constructor
  · intro le
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk,rfl⟩ := into_onto J i
    have m := mem_outerSet.mp (le (mem_innerSet.mpr ⟨hk,hi⟩))
    rwa [(out_eq J k).mpr hk] at m
  intro mem k hk
  exact mem_outerSet.mpr (by rw [(out_eq J k).mpr (mem_innerSet.mp hk).1]; exact mem)

theorem outer_not_inner (J : Join t s n a) (U : C.Vertex) (S : Cluster s) :
    ¬ outerSet J U.val ⊆ innerSet J S := by
  intro sub
  have only (i : Fin t) (hi : i ∈ U.val) : i = ⟨a,J.mark⟩ := by
    obtain ⟨k,rfl⟩ := out_onto J i
    exact (out_eq J k).mpr (mem_innerSet.mp (sub (mem_outerSet.mpr hi))).1
  obtain ⟨i,j,f⟩ := C.at_vertex U.property
  exact f.ne ((only i f.left).trans (only j f.right).symm)

variable (h : Grafted J C D G)
include h

theorem outer_join (ne : i ≠ j) (q : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    G.join i j = outerSet J (C.join (J.out i) (J.out j)) := by
  rw [← (G.fork ne).domain,← (C.fork (J.out_ne ne q)).domain]
  ext k
  rw [mem_support,mem_outerSet,mem_support,h,Join.ratio,ite_eq_right q]

theorem inner_join (ne : i ≠ j) (hi : i ∈ run n a s) (hj : j ∈ run n a s) :
    G.join i j = innerSet J (D.join (J.into i) (J.into j)) := by
  rw [← (G.fork ne).domain,← (D.fork (J.into_ne ne hi hj)).domain]
  ext k
  rw [mem_support,mem_innerSet,mem_support,h,Join.ratio,ite_eq_left ⟨hi,hj⟩]
  by_cases hk : k ∈ run n a s <;> simp [ne,hk]

end Grafted

end LeanK6.Divisibility.Moduli
end
