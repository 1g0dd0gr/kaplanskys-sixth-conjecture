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

public import LeanK6.Rigidity.BoundaryStrata.Branch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Strata
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold
open scoped Classical

variable {m r : ℕ} [NeZero r]
open Grafted
variable {s t n a : ℕ} {β γ : ℕ → ℕ}

structure Blocks (β : ℕ → ℕ) (m : ℕ) {n : ℕ} (C : Tree n) (V : C.Vertex) : Prop where
  span : ∀ k : Fin n, k ∈ V.val ↔ k.val < β m
  labels : ∀ j : ℕ, j < m →
    ∃ i : Fin n, i.val = β j ∧ i ∈ V.val ∧ ∀ k : Fin n,
      k ∈ Tree.branch V i ↔ β j ≤ k.val ∧ k.val < β (j+1)

def grouped (β : ℕ → ℕ) (m : ℕ) (p : Labelled n r) : Prop :=
  ∃ (C : Tree n) (V : C.Vertex), Moduli.project p.proj = C.coord ∧ Blocks β m C V

theorem relabel {x : Labelled n r} (q : grouped β m x) (e : ∀ a, a ≤ m → γ a = β a) :
    grouped γ m x := by
  obtain ⟨C,V,h,q⟩ := q
  refine ⟨C,V,h,fun k => by rw [q.span,e m le_rfl],?_⟩
  intro j hj
  rw [e j hj.le,e (j+1) hj]
  exact q.labels j hj

theorem smooth_grouped (hm : 2 ≤ m) (x : Labelled m r)
    (h : x.proj ∈ Set.range Roots.toStable) : grouped id m x := by
  let C := reconstruct x.proj
  let V := C.top hm
  have u : V.val = Finset.univ := rfl
  have all (i : Fin m) : i ∈ V.val := by rw [u]; exact Finset.mem_univ _
  refine ⟨C,V,(reconstruct_coord _).symm,fun k => iff_of_true (all _) k.isLt,?_⟩
  intro j hj
  let i : Fin m := ⟨j,hj⟩
  refine ⟨i,rfl,all _,?_⟩
  intro k
  rw [Tree.branch,Finset.mem_filter]
  change (_ ∧ _) ↔ j ≤ k.val ∧ k.val < j+1
  constructor
  · rintro ⟨_,e⟩
    have q : k = i := by
      by_contra ne
      have f := C.fork ne
      have a : C.join k i = V.val := ((Collar.smooth_iff _).mp h _ f.vertex).trans u.symm
      rw [a] at f
      exact f.split e
    rw [q]
    exact ⟨le_rfl,Nat.lt_succ_self _⟩
  intro u'
  have q : k = i := Fin.ext (show k.val = j by omega)
  exact ⟨all _,by rw [q]⟩

theorem grouped_outer {x : Labelled t r} (y : Labelled s r)
    (J : Join t s n a) (q : grouped β m x)
    (e : ∀ k, k ≤ m → γ k = outerCut a s (β k)) :
    grouped γ m (J.glue x y) := by
  obtain ⟨C,V,hx,q⟩ := q
  let D := reconstruct y.proj
  let G := reconstruct (J.glue x y).proj
  have h : Grafted J C D G := by
    rw [Grafted,show G.coord = _ from reconstruct_coord _,labelled_clutch,hx,
      show D.coord = _ from reconstruct_coord _]
  refine ⟨G,h.outside V,(reconstruct_coord _).symm,?_,?_⟩
  · intro k
    change k ∈ outerSet J V.val ↔ _
    rw [mem_outerSet,q.span,out_threshold,e m le_rfl]
  intro j hj
  obtain ⟨i,hi,vi,ki⟩ := q.labels j hj
  obtain ⟨z,hz,pz⟩ := out_start J i
  have vz : z ∈ (h.outside V).val := mem_outerSet.mpr (pz.symm ▸ vi)
  refine ⟨z,by rw [hz,hi,e j hj.le],vz,?_⟩
  intro k
  rw [out_branch h V vz,pz,ki,e j hj.le,e (j+1) hj,out_threshold,
    ← not_lt,← not_lt (a:=k.val),out_threshold]

theorem grouped_inner {x : Labelled s r} (y : Labelled t r)
    (J : Join t s n 0) (q : grouped β m x) (b : ∀ j, j ≤ m → β j ≤ s) :
    grouped β m (J.glue y x) := by
  obtain ⟨D,V,hx,q⟩ := q
  let C := reconstruct y.proj
  let G := reconstruct (J.glue y x).proj
  have h : Grafted J C D G := by
    rw [Grafted,show G.coord = _ from reconstruct_coord _,labelled_clutch,hx,
      show C.coord = _ from reconstruct_coord _]
  refine ⟨G,h.inside V,(reconstruct_coord _).symm,?_,?_⟩
  · intro k
    change k ∈ innerSet J V.val ↔ _
    rw [mem_innerSet,q.span,Join.into_val,mem_run]
    have := b m le_rfl
    split <;> omega
  intro j hj
  obtain ⟨i,hi,vi,ki⟩ := q.labels j hj
  have sn : s ≤ n := by have := J.sum; have := J.mark; omega
  let z : Fin n := ⟨i.val,i.isLt.trans_le sn⟩
  have hz : z ∈ run n 0 s := mem_run.mpr ⟨Nat.zero_le _,by simp [z]⟩
  have pz : J.into z = i := Fin.ext (by rw [J.into_run hz,Nat.sub_zero])
  have vz : z ∈ (h.inside V).val := mem_innerSet.mpr ⟨hz,pz.symm ▸ vi⟩
  refine ⟨z,hi,vz,?_⟩
  intro k
  rw [in_branch h V vz,pz,ki,Join.into_val,mem_run]
  have := b (j+1) hj
  split <;> omega

end LeanK6.Divisibility.RootForms.Strata
end
