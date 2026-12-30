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

public import LeanK6.Rigidity.SphereActions.Model

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

abbrev Cluster (m : ℕ) := Finset (Fin m)

structure Tree (m : ℕ) where
  vertices : Finset (Cluster m)
  point : Cluster m → Fin m → ℂ
  stable : ∀ S ∈ vertices, ∃ i ∈ S, ∃ j ∈ S, point S i ≠ point S j
  separates : ∀ i j, i ≠ j → ∃ S ∈ vertices, i ∈ S ∧ j ∈ S ∧ point S i ≠ point S j
  nested : ∀ {S T}, S ∈ vertices → T ∈ vertices → ∀ {i}, i ∈ S → i ∈ T → S ⊆ T ∨ T ⊆ S
  constant : ∀ {S T}, S ∈ vertices → T ∈ vertices → S ⊂ T →
    ∀ {i j}, i ∈ S → j ∈ S → point T i = point T j

namespace Tree
variable (C : Tree m) {S T : Cluster m} {i j k : Fin m}

structure Fork (S : Cluster m) (i j : Fin m) : Prop where
  vertex : S ∈ C.vertices
  left : i ∈ S
  right : j ∈ S
  split : C.point S i ≠ C.point S j

variable {C}

theorem Fork.ne (f : C.Fork S i j) : i ≠ j := fun h => f.split (congrArg (C.point S) h)

theorem Fork.symm (f : C.Fork S i j) : C.Fork S j i :=
  ⟨f.vertex,f.right,f.left,f.split.symm⟩

theorem Fork.le (f : C.Fork S i j) (v : T ∈ C.vertices) (hi : i ∈ T) (hj : j ∈ T) :
    S ⊆ T := by
  by_contra hn
  have h := (C.nested f.vertex v f.left hi).resolve_left hn
  exact f.split (C.constant v f.vertex ⟨h,hn⟩ hi hj)

theorem Fork.unique (f : C.Fork S i j) (g : C.Fork T i j) : S = T :=
  Subset.antisymm (f.le g.vertex g.left g.right) (g.le f.vertex f.left f.right)

variable (C)

theorem fork_exists (h : i ≠ j) : ∃ S, C.Fork S i j := by
  obtain ⟨S,v,a,b,c⟩ := C.separates i j h
  exact ⟨S,v,a,b,c⟩

theorem at_vertex (v : S ∈ C.vertices) : ∃ i j, C.Fork S i j := by
  obtain ⟨i,hi,j,hj,e⟩ := C.stable S v
  exact ⟨i,j,v,hi,hj,e⟩

def join (i j : Fin m) : Cluster m := if h : i ≠ j then (C.fork_exists h).choose else ∅

theorem fork (h : i ≠ j) : C.Fork (C.join i j) i j := by
  rw [join,dite_eq_left h]
  exact (C.fork_exists h).choose_spec

theorem join_symm (i j : Fin m) : C.join i j = C.join j i := by
  by_cases h : i = j
  · rw [h]
  exact (C.fork h).symm.unique (C.fork (Ne.symm h))

theorem root (hm : 2 ≤ m) : univ ∈ C.vertices := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  obtain ⟨S,v,maximal⟩ := exists_max_image C.vertices card ⟨_,(C.fork h).vertex⟩
  obtain ⟨a,ha,b,_,_⟩ := C.stable _ v
  suffices S = univ by rwa [this] at v
  refine eq_univ_of_forall fun k => ?_
  by_contra hn
  have f := C.fork (show a ≠ k from fun e => hn (e ▸ ha))
  have sub := (C.nested v f.vertex ha f.left).resolve_right fun le => hn (le f.right)
  exact (not_lt.mpr (maximal _ f.vertex)) (card_lt_card ⟨sub,fun le => hn (le f.right)⟩)

theorem parent_exists (v : S ∈ C.vertices) (h : S ≠ univ) :
    ∃ U ∈ C.vertices, S ⊂ U ∧ ∀ T ∈ C.vertices, S ⊂ T → U ⊆ T := by
  obtain ⟨a,ha,b,hb,he⟩ := C.stable _ v
  have hm := Finset.one_lt_card.mpr ⟨a,ha,b,hb,fun e => he (congrArg _ e)⟩
  have h₂ : 2 ≤ m := by simpa using (show 2 ≤ (univ : Cluster m).card from
    hm.trans_le (card_le_univ S |>.trans_eq card_univ.symm))
  let larger := C.vertices.filter (fun U => S ⊂ U)
  obtain ⟨U,hu,minimal⟩ := exists_min_image larger card
    ⟨univ,mem_filter.mpr ⟨C.root h₂,⟨subset_univ _,fun le => h (Subset.antisymm (subset_univ _) le)⟩⟩⟩
  obtain ⟨vu,su⟩ := mem_filter.mp hu
  refine ⟨U,vu,su,fun T vt st => ?_⟩
  rcases C.nested vu vt (su.1 ha) (st.1 ha) with sub|sub
  · exact sub
  exact (eq_of_subset_of_card_le sub (minimal T (mem_filter.mpr ⟨vt,st⟩))).symm.subset

theorem child_of_coincidence (v : S ∈ C.vertices) (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) (same : C.point S i = C.point S j) :
    ∃ T ∈ C.vertices, T ⊂ S ∧ ∀ k, k ∈ T ↔ k ∈ S ∧ C.point S k = C.point S i := by
  have f := C.fork ne
  have lt : C.join i j ⊂ S := ⟨f.le v hi hj,fun le => by
    have e := Subset.antisymm (f.le v hi hj) le
    exact f.split (e.symm ▸ same)⟩
  let smaller := C.vertices.filter (fun T => i ∈ T ∧ T ⊂ S)
  obtain ⟨T,ht,maximal⟩ := exists_max_image smaller card
    ⟨_,mem_filter.mpr ⟨f.vertex,f.left,lt⟩⟩
  obtain ⟨vt,hi',sub⟩ := mem_filter.mp ht
  refine ⟨T,vt,sub,fun k => ⟨fun hk => ⟨sub.1 hk,C.constant vt v sub hk hi'⟩,?_⟩⟩
  rintro ⟨hk,hk'⟩
  by_contra out
  have g := C.fork (show k ≠ i from fun e => out (e.symm ▸ hi'))
  have small : C.join k i ⊂ S := ⟨g.le v hk hi,fun le => by
    have e := Subset.antisymm (g.le v hk hi) le
    exact g.split (e.symm ▸ hk')⟩
  have le := (C.nested vt g.vertex hi' g.right).resolve_right fun h => out (h g.left)
  exact (not_lt.mpr (maximal _ (mem_filter.mpr ⟨g.vertex,g.right,small⟩)))
    (card_lt_card ⟨le,fun h => out (h g.left)⟩)

end Tree
end LeanK6.Divisibility.Moduli
end
