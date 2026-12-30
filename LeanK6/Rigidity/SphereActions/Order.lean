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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

set_option autoImplicit false

/-! §4.1. An order of the marks in which clusters are intervals. For m points
of a metric space there is an order in which the distance of the ends of an
interval controls the distances inside it, with a constant depending only on
m. In the limit of a family of configurations, the marks which come together
faster than the others are then consecutive, so that the limit is read off
from the intervals of marks. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres

variable {X : Type*} [PseudoMetricSpace X]

/-- The ends of an interval of a list control the distances inside it. -/
def Spread (c : ℝ) (p : List X) : Prop :=
  ∀ i k j : ℕ, ∀ (_ : i ≤ k) (_ : k ≤ j) (hj : j < p.length),
    dist (p[i]'(by omega)) (p[k]'(by omega)) ≤ c * dist (p[i]'(by omega)) p[j] ∧
      dist (p[k]'(by omega)) p[j] ≤ c * dist (p[i]'(by omega)) p[j]

theorem Spread.mono {c d : ℝ} (h : c ≤ d) {p : List X} (hp : Spread c p) : Spread d p :=
  fun i k j hik hkj hj => ⟨(hp i k j hik hkj hj).1.trans (mul_le_mul_of_nonneg_right h dist_nonneg),
    (hp i k j hik hkj hj).2.trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

theorem spread_nil (c : ℝ) : Spread c ([] : List X) := fun i k j _ _ hj => by simp at hj

theorem spread_single {c : ℝ} (hc : 0 ≤ c) (x : X) : Spread c [x] := fun i k j hik hkj hj => by
  have e : j = 0 := by simpa using hj
  obtain rfl : k = 0 := by omega
  obtain rfl : i = 0 := by omega
  subst e
  simp [dist_self]

/-- Two separated groups of points can be put next to each other. -/
theorem Spread.append {c : ℝ} {p q : List X} (hp : Spread c p) (hq : Spread c q)
    (h : ∀ x ∈ p, ∀ y ∈ q, ∀ u ∈ p ++ q, ∀ v ∈ p ++ q, dist u v ≤ c * dist x y) :
    Spread c (p ++ q) := by
  intro i k j hik hkj hj
  rw [List.length_append] at hj
  by_cases hjp : j < p.length
  · simp only [List.getElem_append_left hjp,
      List.getElem_append_left (show k < p.length by omega),
      List.getElem_append_left (show i < p.length by omega)]
    exact hp i k j hik hkj hjp
  by_cases hip : i < p.length
  · have hu (n : ℕ) (hn : n < (p ++ q).length) : (p ++ q)[n] ∈ p ++ q := List.getElem_mem hn
    rw [List.getElem_append_left hip,List.getElem_append_right (by omega : p.length ≤ j)]
    have hx : p[i] ∈ p := List.getElem_mem hip
    have hy : q[j - p.length] ∈ q := List.getElem_mem (by omega)
    refine ⟨?_,?_⟩
    · have a := h _ hx _ hy (p ++ q)[i] (hu i (by simp; omega)) (p ++ q)[k] (hu k (by simp; omega))
      rwa [List.getElem_append_left hip] at a
    · have a := h _ hx _ hy (p ++ q)[k] (hu k (by simp; omega)) (p ++ q)[j] (hu j (by simp; omega))
      rwa [List.getElem_append_right (by omega : p.length ≤ j)] at a
  · simp only [List.getElem_append_right (show p.length ≤ j by omega),
      List.getElem_append_right (show p.length ≤ k by omega),
      List.getElem_append_right (show p.length ≤ i by omega)]
    exact hq (i-p.length) (k-p.length) (j-p.length) (by omega) (by omega) (by omega)

variable {ι : Type*} [DecidableEq ι]

/-- A gap in the distances from a point splits a finite set into two groups
whose distance is at least the diameter over the number of points. -/
theorem exists_split (z : ι → X) (s : Finset ι) {u v : ι} (hu : u ∈ s) (hv : v ∈ s)
    (hD : 0 < dist (z u) (z v)) (hs : ∀ x ∈ s, ∀ y ∈ s, dist (z x) (z y) ≤ dist (z u) (z v)) :
    ∃ a ⊆ s, a.Nonempty ∧ (s \ a).Nonempty ∧ ∀ x ∈ a, ∀ y ∈ s \ a,
      dist (z u) (z v) ≤ s.card * dist (z x) (z y) := by
  set D := dist (z u) (z v) with hDdef
  have hn : 0 < s.card := Finset.card_pos.mpr ⟨u,hu⟩
  have hn' : (0 : ℝ) < s.card := by exact_mod_cast hn
  have key : ∃ k < s.card, ∀ x ∈ s, ¬ (k * D ≤ s.card * dist (z u) (z x) ∧
      s.card * dist (z u) (z x) < (k+1) * D) := by
    by_contra h
    push Not at h
    have : Nonempty ι := ⟨u⟩
    choose! g hg using h
    have inj : Set.InjOn g (Finset.range s.card) := by
      intro a ha b hb e
      rw [Finset.coe_range,Set.mem_Iio] at ha hb
      have ha' := (hg a ha).2
      have hb' := (hg b hb).2
      rw [e] at ha'
      have h1 : (a : ℝ) * D < (b+1) * D := ha'.1.trans_lt hb'.2
      have h2 : (b : ℝ) * D < (a+1) * D := hb'.1.trans_lt ha'.2
      have h3 : (a : ℝ) < b+1 := lt_of_mul_lt_mul_right h1 hD.le
      have h4 : (b : ℝ) < a+1 := lt_of_mul_lt_mul_right h2 hD.le
      have h5 : a < b+1 := by exact_mod_cast h3
      have h6 : b < a+1 := by exact_mod_cast h4
      omega
    have sub : insert v ((Finset.range s.card).image g) ⊆ s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
        exact (hg k (Finset.mem_range.mp hk)).1
    have ne : v ∉ (Finset.range s.card).image g := by
      intro hx
      obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h := (hg k hk').2.2
      rw [e,← hDdef] at h
      have h1 : (s.card : ℝ) < k+1 := lt_of_mul_lt_mul_right h hD.le
      have h2 : s.card < k+1 := by exact_mod_cast h1
      omega
    have c := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem ne,Finset.card_image_of_injOn inj,Finset.card_range] at c
    omega
  obtain ⟨k,hk,hgap⟩ := key
  have hk' : ((k : ℝ)+1) ≤ s.card := by exact_mod_cast hk
  refine ⟨s.filter fun x => s.card * dist (z u) (z x) < k * D,Finset.filter_subset _ _,?_,?_,?_⟩
  · refine ⟨u,Finset.mem_filter.mpr ⟨hu,?_⟩⟩
    rw [dist_self,mul_zero]
    have h0 := hgap u hu
    rw [dist_self,mul_zero,not_and_or,not_le,not_lt] at h0
    rcases h0 with h0 | h0
    · exact h0
    · nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · refine ⟨v,Finset.mem_sdiff.mpr ⟨hv,fun h => ?_⟩⟩
    have h1 := (Finset.mem_filter.mp h).2
    rw [← hDdef] at h1
    have h2 : (s.card : ℝ) < k := lt_of_mul_lt_mul_right h1 hD.le
    linarith
  · intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨hys,hy0⟩ := Finset.mem_sdiff.mp hy
    have hy1 : k * D ≤ s.card * dist (z u) (z y) := by
      by_contra h
      exact hy0 (Finset.mem_filter.mpr ⟨hys,not_le.mp h⟩)
    have hy2 : (k+1) * D ≤ s.card * dist (z u) (z y) := by
      by_contra h
      exact hgap y hys ⟨hy1,not_le.mp h⟩
    have tri := dist_triangle (z u) (z x) (z y)
    nlinarith [mul_le_mul_of_nonneg_left tri hn'.le]

/-- There is an order of finitely many points in which every interval has
diameter at most the number of points times the distance of its ends. -/
theorem exists_spread (z : ι → X) (s : Finset ι) :
    ∃ p : List ι, p.Nodup ∧ p.toFinset = s ∧ Spread (s.card : ℝ) (p.map z) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h0 : ∀ x ∈ s, ∀ y ∈ s, dist (z x) (z y) = 0
    · refine ⟨s.toList,s.nodup_toList,s.toList_toFinset,fun i k j hik hkj hj => ?_⟩
      rw [List.length_map] at hj
      have mem (n : ℕ) (hn : n < s.toList.length) : s.toList[n] ∈ s :=
        Finset.mem_toList.mp (List.getElem_mem hn)
      simp only [List.getElem_map]
      rw [h0 _ (mem i (by omega)) _ (mem k (by omega)),h0 _ (mem i (by omega)) _ (mem j hj),
        h0 _ (mem k (by omega)) _ (mem j hj),mul_zero]
      exact ⟨le_rfl,le_rfl⟩
    push Not at h0
    obtain ⟨x₀,hx₀,y₀,hy₀,hne⟩ := h0
    obtain ⟨⟨u,v⟩,huv,hmax⟩ := (s ×ˢ s).exists_max_image (fun q => dist (z q.1) (z q.2))
      ⟨(x₀,y₀),Finset.mk_mem_product hx₀ hy₀⟩
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    have hs : ∀ x ∈ s, ∀ y ∈ s, dist (z x) (z y) ≤ dist (z u) (z v) :=
      fun x hx y hy => hmax (x,y) (Finset.mk_mem_product hx hy)
    have hD : 0 < dist (z u) (z v) :=
      (lt_of_le_of_ne dist_nonneg (Ne.symm hne)).trans_le (hs x₀ hx₀ y₀ hy₀)
    obtain ⟨a,ha,hane,hbne,hsep⟩ := exists_split z s hu hv hD hs
    have ha' : a ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨ha,fun e => ?_⟩
      rw [e,Finset.sdiff_self] at hbne
      exact Finset.not_nonempty_empty hbne
    have hb' : s \ a ⊂ s := Finset.sdiff_ssubset ha hane
    obtain ⟨p,hp,hpa,hps⟩ := ih a ha'
    obtain ⟨q,hq,hqb,hqs⟩ := ih (s \ a) hb'
    have memp (x : ι) : x ∈ p ↔ x ∈ a := by rw [← hpa,List.mem_toFinset]
    have memq (x : ι) : x ∈ q ↔ x ∈ s \ a := by rw [← hqb,List.mem_toFinset]
    refine ⟨p ++ q,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨hp,hq,fun x hx y hy e => ?_⟩
      subst e
      exact (Finset.mem_sdiff.mp ((memq x).mp hy)).2 ((memp x).mp hx)
    · rw [List.toFinset_append,hpa,hqb,Finset.union_sdiff_of_subset ha]
    · rw [List.map_append]
      have ca : (a.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card ha
      have cb : ((s \ a).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hb'.subset
      refine (hps.mono ca).append (hqs.mono cb) ?_
      intro x hx y hy u' hu' v' hv'
      obtain ⟨x,hx₁,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,hy₁,rfl⟩ := List.mem_map.mp hy
      rw [← List.map_append] at hu' hv'
      obtain ⟨u',hu₁,rfl⟩ := List.mem_map.mp hu'
      obtain ⟨v',hv₁,rfl⟩ := List.mem_map.mp hv'
      have mem (w : ι) (hw : w ∈ p ++ q) : w ∈ s := by
        rcases List.mem_append.mp hw with hw | hw
        · exact ha ((memp w).mp hw)
        · exact (Finset.mem_sdiff.mp ((memq w).mp hw)).1
      exact (hs u' (mem u' hu₁) v' (mem v' hv₁)).trans
        (hsep x ((memp x).mp hx₁) y ((memq y).mp hy₁))

/-- An order of the marks in which the ends of an interval control the
distances inside it. -/
theorem exists_order {m : ℕ} (z : Fin m → X) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i k j : Fin m, i ≤ k → k ≤ j →
      dist (z (σ i)) (z (σ k)) ≤ m * dist (z (σ i)) (z (σ j)) ∧
        dist (z (σ k)) (z (σ j)) ≤ m * dist (z (σ i)) (z (σ j)) := by
  obtain ⟨p,hp,he,hs⟩ := exists_spread z Finset.univ
  have hl : p.length = m := by
    rw [← List.toFinset_card_of_nodup hp,he,Finset.card_univ,Fintype.card_fin]
  have inj : Function.Injective fun i : Fin m => p[i.val]'(by omega) := by
    intro i j e
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp).mp e)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),fun i k j hik hkj => ?_⟩
  have h := hs i.val k.val j.val hik hkj (by rw [List.length_map]; omega)
  simp only [List.getElem_map,Finset.card_univ,Fintype.card_fin] at h
  exact h

end LeanK6.PeriodMaps.Spheres
end
