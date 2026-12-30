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

public import LeanK6.Rigidity.SphereActions.Glue

@[expose] public section

set_option autoImplicit false

/-! §4.2. Clutching of labelled stable spheres does not depend on the order
in which the nodes of a stable tree are formed. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

namespace Join
variable {r : ℕ} [NeZero r]

section Nested
variable {t s u m l n a b : ℕ} (J₁ : Join t s m a) (J₂ : Join m u n (a+b)) (J₃ : Join s u l b)
  (J₄ : Join t l n a)
include J₁ J₂ J₃ J₄

theorem nested_run (i : Fin n) : (i ∈ run n (a+b) u → i ∈ run n a l) ∧
    (J₂.out i ∈ run m a s ↔ i ∈ run n a l) ∧ J₁.out (J₂.out i) = J₄.out i ∧
    (i ∈ run n a l → (J₄.into i ∈ run l b u ↔ i ∈ run n (a+b) u) ∧
      J₁.into (J₂.out i) = J₃.out (J₄.into i)) ∧
    (i ∈ run n (a+b) u → J₃.into (J₄.into i) = J₂.into i) := by
  have := i.isLt
  have := J₁.sum
  have := J₂.sum
  have := J₃.sum
  have := J₄.sum
  have := J₁.mark
  have := J₃.mark
  have := J₁.one
  have := J₂.one
  simp only [mem_run,Fin.ext_iff,out_val,into_val]
  refine ⟨?_,?_,?_,?_,?_⟩
  · omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro h
    constructor
    · split_ifs; omega
    · split_ifs <;> omega
  · intro h
    split_ifs <;> omega

theorem graft_nested (x : Stable t r) (y : Stable s r) (z : Stable u r) :
    J₄.graft x (J₃.graft y z) = J₂.graft (J₁.graft x y) z := by
  apply Subtype.ext
  funext i j k
  obtain ⟨i₁,i₂,i₃,i₄,i₅⟩ := nested_run J₁ J₂ J₃ J₄ i
  obtain ⟨j₁,j₂,j₃,j₄,j₅⟩ := nested_run J₁ J₂ J₃ J₄ j
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := nested_run J₁ J₂ J₃ J₄ k
  change J₄.ratio x.val (J₃.ratio y.val z.val) i j k = J₂.ratio (J₁.ratio x.val y.val) z.val i j k
  unfold ratio
  simp only [i₂,j₂,k₂,i₃,j₃,k₃]
  by_cases h : i ∈ run n (a+b) u ∧ k ∈ run n (a+b) u
  · have hi := i₁ h.1
    have hk := k₁ h.2
    rw [ite_eq_left ⟨hi,hk⟩,ite_eq_left h]
    by_cases hj : j ∈ run n (a+b) u
    · rw [ite_eq_left (j₁ hj),ite_eq_left hj,ite_eq_left ⟨(i₄ hi).1.mpr h.1,(k₄ hk).1.mpr h.2⟩,
        ite_eq_left ((j₄ (j₁ hj)).1.mpr hj),i₅ h.1,j₅ hj,k₅ h.2]
    · rw [ite_eq_right hj]
      by_cases hj' : j ∈ run n a l
      · rw [ite_eq_left hj',ite_eq_left ⟨(i₄ hi).1.mpr h.1,(k₄ hk).1.mpr h.2⟩,
          ite_eq_right fun q => hj ((j₄ hj').1.mp q)]
        refine if_congr ?_ rfl rfl
        constructor
        · intro e
          by_contra ne
          exact J₄.into_ne ne hi hk e
        · rintro rfl
          rfl
      · rw [ite_eq_right hj']
  · rw [ite_eq_right h]
    by_cases h' : i ∈ run n a l ∧ k ∈ run n a l
    · rw [ite_eq_left h',ite_eq_left h']
      by_cases hj : j ∈ run n a l
      · rw [ite_eq_left hj,ite_eq_left hj,
          ite_eq_right fun q => h ⟨(i₄ h'.1).1.mp q.1,(k₄ h'.2).1.mp q.2⟩,(i₄ h'.1).2,(j₄ hj).2,
          (k₄ h'.2).2]
      · rw [ite_eq_right hj,ite_eq_right hj]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro rfl
          rfl
        · intro e
          by_contra ne
          exact J₂.out_ne ne h e
    · rw [ite_eq_right h',ite_eq_right h']

/-- Refinement of the tree for nested disks. -/
theorem glue_nested (x : Labelled t r) (y : Labelled s r) (z : Labelled u r) :
    J₄.glue x (J₃.glue y z) = J₂.glue (J₁.glue x y) z := by
  have : Nonempty (Univ t) := ⟨Univ.base t⟩
  have : Nonempty (Univ s) := ⟨Univ.base s⟩
  have : Nonempty (Univ u) := ⟨Univ.base u⟩
  obtain ⟨y₁,h₁⟩ := (chamber_connected (m := t) (r := r)).nonempty
  obtain ⟨y₂,h₂⟩ := (chamber_connected (m := s) (r := r)).nonempty
  obtain ⟨y₃,h₃⟩ := (chamber_connected (m := u) (r := r)).nonempty
  have c₁ : Continuous fun p : Labelled t r × (Labelled s r × Labelled u r) =>
      J₄.glue p.1 (J₃.glue p.2.1 p.2.2) :=
    J₄.glue_continuous.comp (continuous_fst.prodMk (J₃.glue_continuous.comp continuous_snd))
  have c₂ : Continuous fun p : Labelled t r × (Labelled s r × Labelled u r) =>
      J₂.glue (J₁.glue p.1 p.2.1) p.2.2 :=
    J₂.glue_continuous.comp ((J₁.glue_continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have e := ((paving t r).prod ((paving s r).prod (paving u r))).lift_unique
    (Labelled.isCoveringMap (m := n) (r := r)) c₁ c₂ (fun p => by
      rw [glue_proj,glue_proj,glue_proj,glue_proj,graft_nested J₁ J₂ J₃ J₄])
    (x₀ := (lifted y₁,(lifted y₂,lifted y₃))) (by
      change J₄.glue (lifted y₁) (J₃.glue (lifted y₂) (lifted y₃)) =
        J₂.glue (J₁.glue (lifted y₁) (lifted y₂)) (lifted y₃)
      rw [J₃.glue_lifted h₂ h₃,J₁.glue_lifted h₁ h₂,J₄.glue_lifted h₁ (J₃.graft_chamber h₂ h₃),
        J₂.glue_lifted (J₁.graft_chamber h₁ h₂) h₃,graft_nested J₁ J₂ J₃ J₄])
  exact congrFun e (x,(y,z))

end Nested

section Disjoint
variable {t s u m l n a b c : ℕ} (J₁ : Join t s m b) (J₂ : Join m u n a) (J₃ : Join t u l a)
  (J₄ : Join l s n c) (hab : a < b) (hc : c+1 = b+u)
include J₁ J₂ J₃ J₄ hab hc

theorem disjoint_run (i : Fin n) : (J₂.out i ∈ run m b s ↔ i ∈ run n c s) ∧
    (J₄.out i ∈ run l a u ↔ i ∈ run n a u) ∧ ¬ (i ∈ run n a u ∧ i ∈ run n c s) ∧
    J₁.out (J₂.out i) = J₃.out (J₄.out i) ∧
    (i ∈ run n c s → J₁.into (J₂.out i) = J₄.into i) ∧
    (i ∈ run n a u → J₃.into (J₄.out i) = J₂.into i) := by
  have := i.isLt
  have := J₁.sum
  have := J₂.sum
  have := J₃.sum
  have := J₄.sum
  have := J₁.mark
  have := J₃.mark
  have := J₁.one
  have := J₂.one
  simp only [mem_run,Fin.ext_iff,out_val,into_val]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega
  · intro h
    split_ifs <;> omega
  · intro h
    split_ifs <;> omega

theorem graft_disjoint (x : Stable t r) (y : Stable s r) (z : Stable u r) :
    J₂.graft (J₁.graft x y) z = J₄.graft (J₃.graft x z) y := by
  apply Subtype.ext
  funext i j k
  obtain ⟨i₁,i₂,i₃,i₄,i₅,i₆⟩ := disjoint_run J₁ J₂ J₃ J₄ hab hc i
  obtain ⟨j₁,j₂,j₃,j₄,j₅,j₆⟩ := disjoint_run J₁ J₂ J₃ J₄ hab hc j
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆⟩ := disjoint_run J₁ J₂ J₃ J₄ hab hc k
  change J₂.ratio (J₁.ratio x.val y.val) z.val i j k = J₄.ratio (J₃.ratio x.val z.val) y.val i j k
  unfold ratio
  simp only [i₁,j₁,k₁,i₂,j₂,k₂,i₄,j₄,k₄]
  have same (h : ¬ (i ∈ run n a u ∧ k ∈ run n a u)) : J₂.out i = J₂.out k ↔ i = k := by
    constructor
    · intro e
      by_contra ne
      exact J₂.out_ne ne h e
    · rintro rfl
      rfl
  have same' (h : ¬ (i ∈ run n c s ∧ k ∈ run n c s)) : J₄.out i = J₄.out k ↔ i = k := by
    constructor
    · intro e
      by_contra ne
      exact J₄.out_ne ne h e
    · rintro rfl
      rfl
  by_cases h : i ∈ run n a u ∧ k ∈ run n a u
  · have h' : ¬ (i ∈ run n c s ∧ k ∈ run n c s) := fun q => i₃ ⟨h.1,q.1⟩
    rw [ite_eq_left h,ite_eq_right h',ite_eq_left h]
    by_cases hj : j ∈ run n a u
    · rw [ite_eq_left hj,ite_eq_left hj,i₆ h.1,j₆ hj,k₆ h.2]
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact if_congr (same' h').symm rfl rfl
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases h' : i ∈ run n c s ∧ k ∈ run n c s
    · rw [ite_eq_left h',ite_eq_left h']
      by_cases hj : j ∈ run n c s
      · rw [ite_eq_left hj,ite_eq_left hj,i₅ h'.1,j₅ hj,k₅ h'.2]
      · rw [ite_eq_right hj,ite_eq_right hj]
        exact if_congr (same h) rfl rfl
    · rw [ite_eq_right h',ite_eq_right h']

/-- Refinement of the tree for disjoint disks. -/
theorem glue_disjoint (x : Labelled t r) (y : Labelled s r) (z : Labelled u r) :
    J₂.glue (J₁.glue x y) z = J₄.glue (J₃.glue x z) y := by
  have : Nonempty (Univ t) := ⟨Univ.base t⟩
  have : Nonempty (Univ s) := ⟨Univ.base s⟩
  have : Nonempty (Univ u) := ⟨Univ.base u⟩
  obtain ⟨y₁,h₁⟩ := (chamber_connected (m := t) (r := r)).nonempty
  obtain ⟨y₂,h₂⟩ := (chamber_connected (m := s) (r := r)).nonempty
  obtain ⟨y₃,h₃⟩ := (chamber_connected (m := u) (r := r)).nonempty
  have c₁ : Continuous fun p : Labelled t r × (Labelled s r × Labelled u r) =>
      J₂.glue (J₁.glue p.1 p.2.1) p.2.2 :=
    J₂.glue_continuous.comp ((J₁.glue_continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have c₂ : Continuous fun p : Labelled t r × (Labelled s r × Labelled u r) =>
      J₄.glue (J₃.glue p.1 p.2.2) p.2.1 :=
    J₄.glue_continuous.comp ((J₃.glue_continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp continuous_snd))
  have e := ((paving t r).prod ((paving s r).prod (paving u r))).lift_unique
    (Labelled.isCoveringMap (m := n) (r := r)) c₁ c₂ (fun p => by
      rw [glue_proj,glue_proj,glue_proj,glue_proj,graft_disjoint J₁ J₂ J₃ J₄ hab hc])
    (x₀ := (lifted y₁,(lifted y₂,lifted y₃))) (by
      change J₂.glue (J₁.glue (lifted y₁) (lifted y₂)) (lifted y₃) =
        J₄.glue (J₃.glue (lifted y₁) (lifted y₃)) (lifted y₂)
      rw [J₁.glue_lifted h₁ h₂,J₃.glue_lifted h₁ h₃,J₂.glue_lifted (J₁.graft_chamber h₁ h₂) h₃,
        J₄.glue_lifted (J₃.graft_chamber h₁ h₃) h₂,graft_disjoint J₁ J₂ J₃ J₄ hab hc])
  exact congrFun e (x,(y,z))

end Disjoint
end Join

end LeanK6.PeriodMaps.Spheres
end
