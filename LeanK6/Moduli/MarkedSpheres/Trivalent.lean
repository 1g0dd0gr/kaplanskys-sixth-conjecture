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

public import LeanK6.Moduli.MarkedSpheres.Dimension
public import LeanK6.Moduli.MarkedSpheres.StableLimit
public import LeanK6.Moduli.Stacks.Orbifolds.RootedPaths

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

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree

def combPosition (S : Cluster m) (i : Fin m) : ℂ := if ∀ j ∈ S, j ≤ i then 1 else 0

theorem comb_at {i : Fin m} : combPosition (Iic i) i = 1 :=
  ite_eq_left (fun _ h => mem_Iic.mp h)

theorem comb_below {i j : Fin m} (h : i < j) : combPosition (Iic j) i = 0 :=
  ite_eq_right (fun x => h.not_ge (x j (mem_Iic.mpr le_rfl)))

def comb (m : ℕ) : Tree m where
  vertices := (univ.filter fun i : Fin m => 0 < i.val).image Iic
  point := combPosition
  stable := by
    intro S h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hn := (mem_filter.mp hi).2
    let j : Fin m := ⟨0,by omega⟩
    have hj : j < i := hn
    exact ⟨j,mem_Iic.mpr hj.le,i,mem_Iic.mpr le_rfl,by rw [comb_at,comb_below hj];exact zero_ne_one⟩
  separates := by
    intro i j h
    rcases lt_or_gt_of_ne h with he|he
    · refine ⟨Iic j,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩,
        mem_Iic.mpr he.le,mem_Iic.mpr le_rfl,?_⟩
      rw [comb_at,comb_below he]
      exact zero_ne_one
    · refine ⟨Iic i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩,
        mem_Iic.mpr le_rfl,mem_Iic.mpr he.le,?_⟩
      rw [comb_at,comb_below he]
      exact one_ne_zero
  nested := by
    intro S T s t _ _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp s
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    exact (le_total i j).imp (fun l => Iic_subset_Iic.mpr l) (fun l => Iic_subset_Iic.mpr l)
  constant := by
    intro S T s t h i j hi hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp s
    obtain ⟨l,_,rfl⟩ := mem_image.mp t
    have hkl := lt_of_not_ge (fun w : l ≤ k => h.2 (Iic_subset_Iic.mpr w))
    rw [comb_below (lt_of_le_of_lt (mem_Iic.mp hi) hkl),
      comb_below (lt_of_le_of_lt (mem_Iic.mp hj) hkl)]

def Trivalent (C : Tree m) : Prop := IsEmpty C.Free

theorem comb_trivalent (m : ℕ) : (comb m).Trivalent := by
  constructor
  rintro ⟨V,i,h,ha,hb⟩
  have u := mt (Canonical.unique h (canonical_first V)) ha
  have v := mt (Canonical.unique h (canonical_second V)) hb
  have w := (anchors V).split
  change combPosition _ _ ≠ combPosition _ _ at u v w
  unfold combPosition at u v w
  split_ifs at u v w <;> contradiction

theorem Trivalent.valence {C : Tree m} (h : C.Trivalent) (V : C.Vertex) :
    Fintype.card {i // Canonical V i} + 1 = 3 := by
  have : IsEmpty (Slot V) := ⟨fun x => h.false ⟨V,x⟩⟩
  rw [← Fintype.card_congr (split_slot V),Fintype.card_sum,Fintype.card_bool,
    Fintype.card_eq_zero]

theorem Trivalent.nodes {C : Tree m} (h : C.Trivalent) (hm : 2 ≤ m) :
    Fintype.card C.Node = m-2 := by
  have : IsEmpty C.Free := h
  have d := C.dimension hm
  rwa [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Fintype.card_eq_zero,zero_add] at d

end Tree

variable [NeZero r]

def Trivalent (x : Labelled m r) : Prop :=
  ∃ C : Tree m, C.Trivalent ∧ project x.proj = C.coord

theorem trivalent_exists (m r : ℕ) [NeZero r] : ∃ x : Labelled m r, Trivalent x := by
  obtain ⟨z,h⟩ := (Tree.comb m).exists_stable r
  obtain ⟨x,rfl⟩ := labelled_surj z
  exact ⟨x,Tree.comb m,Tree.comb_trivalent m,h⟩

def trivalent (m r : ℕ) [NeZero r] : Labelled m r := (trivalent_exists m r).choose

theorem is_trivalent (m r : ℕ) [NeZero r] : Trivalent (trivalent m r) :=
  (trivalent_exists m r).choose_spec

end LeanK6.Divisibility.Moduli
end
