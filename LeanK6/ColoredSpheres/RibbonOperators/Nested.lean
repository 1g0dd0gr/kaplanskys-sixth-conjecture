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

public import LeanK6.ColoredSpheres.RibbonOperators.Turns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Finite pure generators, nested and disjoint cut commutations -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids

variable {G : Type*} [Group G] (m : ℕ)

theorem chosen_subset {s : Set G} {x : G} (h : x ∈ Subgroup.closure s) :
    ∃ t : Finset G, (t : Set G) ⊆ s ∧ x ∈ Subgroup.closure (t : Set G) := by
  classical
  induction h using Subgroup.closure_induction with
  | mem a ha =>
    exact ⟨{a},by simpa using ha,Subgroup.subset_closure (by simp)⟩
  | one => exact ⟨∅,by simp,Subgroup.one_mem _⟩
  | inv a _ ih =>
    obtain ⟨t,ht,hx⟩ := ih
    exact ⟨t,ht,Subgroup.inv_mem _ hx⟩
  | mul a b _ _ ih ig =>
    obtain ⟨t,ht,hx⟩ := ih
    obtain ⟨u,hu,hy⟩ := ig
    refine ⟨t∪u,by rw [Finset.coe_union]; exact Set.union_subset ht hu,?_⟩
    rw [Finset.coe_union]
    exact Subgroup.mul_mem _ (Subgroup.closure_mono Set.subset_union_left hx)
      (Subgroup.closure_mono Set.subset_union_right hy)

theorem choose_generators {s : Set G} {H : Subgroup G} (h : Subgroup.closure s = H)
    (hf : H.FG) : ∃ t : Finset G, Subgroup.closure (t : Set G) = H ∧ (t : Set G) ⊆ s := by
  classical
  obtain ⟨t,ht⟩ := Subgroup.isMulFG_iff.mp hf
  have he (x : t) : x.val ∈ Subgroup.closure s := by
    rw [h,← ht]
    exact Subgroup.subset_closure x.property
  choose U hu hg using fun x : t => chosen_subset (he x)
  let W := Finset.univ.biUnion U
  have hw : (W : Set G) ⊆ s := by
    intro a ha
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp ha
    exact hu x h
  refine ⟨W,le_antisymm (h ▸ Subgroup.closure_mono hw) ?_,hw⟩
  rw [← ht,Subgroup.closure_le]
  intro x hx
  apply Subgroup.closure_mono _ (hg ⟨x,hx⟩)
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hy⟩

theorem turn_generators {α : Type*} (p : List α) :
    ∃ t : Finset (colored p), Subgroup.closure (t : Set (colored p)) = pure (colored p) ∧
      (t : Set (colored p)) ⊆ turns p :=
  choose_generators (turns_generate p) (pureFG _ (ordered_le p))

variable {m} {g : Disk m} {l t i j : ℕ}

theorem commute_over (h : ∀ j, l ≤ j → j < l+t → Commute g (gen m j)) :
    Commute g (over m l t) := by
  induction t generalizing l with
  | zero => exact Commute.one_right _
  | succ t ih =>
    rw [over]
    exact (ih (l := l+1) (fun j _ _ => h j (by omega) (by omega))).mul_right
      (h l le_rfl (by omega))

theorem commute_under (h : ∀ j, l ≤ j → j < l+t → Commute g (gen m j)) :
    Commute g (under m l t) := by
  induction t generalizing l with
  | zero => exact Commute.one_right _
  | succ t ih =>
    rw [under]
    exact (h l le_rfl (by omega)).mul_right
      (ih (l := l+1) (fun j _ _ => h j (by omega) (by omega)))

theorem commute_twist (h : ∀ j, l ≤ j → j+1 < l+t → Commute g (gen m j)) :
    Commute g (twist m l t) := by
  induction t generalizing l with
  | zero => exact Commute.one_right _
  | succ t ih =>
    rw [twist]
    have ht (j) (hj : l ≤ j) (h' : j < l+t) := h j hj (by omega)
    exact ((commute_under ht).mul_right (commute_over ht)).mul_right
      (ih (l := l+1) (fun j _ _ => h j (by omega) (by omega)))

theorem over_shift (ht : l+t < m) (hi : l ≤ i) (hj : i+1 < l+t) :
    over m l t * gen m (i+1) = gen m i * over m l t := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    by_cases he : l = i
    · subst i
      cases t with
      | zero => omega
      | succ t =>
        have hc : Commute (gen m l) (over m (l+2) t) :=
          commute_over fun j _ _ => (relations m).far l j (by omega)
        rw [over,over,mul_assoc,mul_assoc,← mul_assoc (gen m (l+1)),
          ← (relations m).three l (by omega),← mul_assoc,← mul_assoc,← hc.eq]
        simp only [mul_assoc]
    · rw [over,mul_assoc,(relations m).far l (i+1) (by omega),← mul_assoc,
        ih (l := l+1) (by omega) (by omega) (by omega),mul_assoc]

theorem under_shift (ht : l+t < m) (hi : l ≤ i) (hj : i+1 < l+t) :
    gen m (i+1) * under m l t = under m l t * gen m i := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    by_cases he : l = i
    · subst i
      cases t with
      | zero => omega
      | succ t =>
        have hc : Commute (gen m l) (under m (l+2) t) :=
          commute_under fun j _ _ => (relations m).far l j (by omega)
        rw [under,under,← mul_assoc,← mul_assoc,← (relations m).three l (by omega)]
        simp only [mul_assoc]
        rw [hc.eq]
    · rw [under,← mul_assoc,← (relations m).far l (i+1) (by omega),mul_assoc,
        ih (l := l+1) (by omega) (by omega) (by omega),← mul_assoc]

theorem commute_around_gen (ht : l+t < m) (hi : l < i) (hj : i < l+t) :
    Commute (under m l t * over m l t) (gen m i) := by
  obtain ⟨r,rfl⟩ : ∃ r, i = r+1 := ⟨i-1,by omega⟩
  unfold Commute SemiconjBy
  rw [mul_assoc,over_shift ht (by omega : l ≤ r) (by omega),← mul_assoc,
    ← under_shift ht (by omega : l ≤ r) (by omega),mul_assoc]

theorem commute_around_next (ht : l+t+1 < m) :
    Commute (under m l (t+1) * over m l (t+1))
      (under m (l+1) t * over m (l+1) t) := by
  have h (i) (hi : l+1 ≤ i) (hj : i < l+1+t) :=
    commute_around_gen (m := m) (t := t+1) (l := l) (by omega) (by omega : l < i) (by omega)
  exact (commute_under h).mul_right (commute_over h)

theorem commute_gen_lead (ht : l+t+1 < m) :
    Commute (twist m l (t+2)) (gen m l) := by
  rw [twist,twist,← mul_assoc]
  refine Commute.mul_left ?_ ((commute_twist (g := gen m l)
    fun r _ _ => (relations m).far l r (by omega)).symm)
  have h := (commute_around_next ht).eq
  let x := gen m l
  let a := under m (l+1) t * over m (l+1) t
  have h₀ : under m l (t+1) * over m l (t+1) = x*a*x := by
    rw [under,over]
    simp only [x,a,mul_assoc]
  rw [h₀] at h ⊢
  change x*a*x*a = a*(x*a*x) at h
  change (x*a*x*a)*x = x*(x*a*x*a)
  conv_rhs => rw [h]
  simp only [mul_assoc]

theorem commute_twist_gen (ht : l+t ≤ m) (hi : l ≤ i) (hj : i+1 < l+t) :
    Commute (twist m l t) (gen m i) := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    by_cases h : l = i
    · subst i
      cases t with
      | zero => omega
      | succ t => exact commute_gen_lead (by omega)
    · rw [twist]
      exact (commute_around_gen (by omega) (by omega) (by omega)).mul_left
        (ih (by omega) (by omega) (by omega))

theorem nested (ht : l+t ≤ m) (hi : l ≤ i) (hj : i+j ≤ l+t) :
    Commute (twist m l t) (twist m i j) :=
  commute_twist fun _ _ _ => commute_twist_gen ht (by omega) (by omega)

theorem disjoint (hi : l+t ≤ i) :
    Commute (twist m l t) (twist m i j) := by
  refine commute_twist fun r hr _ => ?_
  exact (commute_twist fun u _ _ => ((relations m).far u r (by omega)).symm).symm

theorem full_complement_commute {α : Type*} (i : α) (p : List α) :
    Commute (full (i::p)) (complement i p) := by
  apply Subtype.ext
  change Commute (twist (p.length+1) 0 (p.length+1)) (twist (p.length+1) 1 p.length)
  exact nested (by omega) (by omega) (by omega)
end LeanK6.ColoredSpheres.Braid.DiskBraids

