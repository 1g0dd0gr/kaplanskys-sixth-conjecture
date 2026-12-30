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

public import LeanK6.Moduli.MarkedSpheres.Laminar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable (C : Tree m) {S T : Cluster m} {i j k : Fin m}

def site (S : Cluster m) (i : Fin m) : ℂ := if i ∈ S then C.point S i else 0

def markings (t : ℂ) (i : Fin m) : ℂ :=
  ∑ T ∈ C.vertices, t ^ (m - T.card) * C.site T i

def scaled (S : Cluster m) (i k : Fin m) (t : ℂ) : ℂ :=
  ∑ T ∈ C.vertices, t ^ (S.card - T.card) * (C.site T k - C.site T i)

theorem scaled_continuous (S : Cluster m) (i k : Fin m) : Continuous (C.scaled S i k) := by
  unfold scaled
  fun_prop

theorem deeper (v : S ∈ C.vertices) (w : T ∈ C.vertices) (hi : i ∈ S) (hk : k ∈ S)
    (d : C.site T k ≠ C.site T i) (ne : T ≠ S) : T.card < S.card := by
  have sub : T ⊆ S ∨ S ⊆ T := by
    by_cases a : i ∈ T
    · exact C.nested w v a hi
    by_cases b : k ∈ T
    · exact C.nested w v b hk
    exact (d (by simp [site,a,b])).elim
  have hn : ¬ S ⊆ T := by
    intro le
    exact d (by rw [site,site,ite_eq_left (le hk),ite_eq_left (le hi)]
                exact C.constant v w (ssubset_of_subset_of_ne le ne.symm) hk hi)
  exact card_lt_card ⟨sub.resolve_right hn,hn⟩

theorem scaled_zero (v : S ∈ C.vertices) (hi : i ∈ S) (hk : k ∈ S) :
    C.scaled S i k 0 = C.point S k - C.point S i := by
  rw [scaled,sum_eq_single_of_mem S v]
  · simp [site,hi,hk]
  intro T w ne
  by_cases d : C.site T k = C.site T i
  · rw [d,sub_self,mul_zero]
  rw [zero_pow (Nat.sub_pos_of_lt (C.deeper v w hi hk d ne)).ne',zero_mul]

theorem factor (v : S ∈ C.vertices) (hi : i ∈ S) (hk : k ∈ S) (t : ℂ) :
    C.markings t k - C.markings t i = t ^ (m - S.card) * C.scaled S i k t := by
  rw [markings,markings,← sum_sub_distrib,scaled,mul_sum]
  refine sum_congr rfl fun T w => ?_
  rw [← mul_sub,← mul_assoc,← pow_add]
  by_cases d : C.site T k = C.site T i
  · rw [d,sub_self,mul_zero,mul_zero]
  have le : T.card ≤ S.card := by
    by_cases he : T = S
    · exact le_of_eq (congrArg card he)
    exact (C.deeper v w hi hk d he).le
  have bound : S.card ≤ m := by simpa using card_le_univ S
  rw [show m - S.card + (S.card - T.card) = m - T.card by omega]

theorem eventually_separated (h : i ≠ j) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.markings t i ≠ C.markings t j := by
  have f := C.fork h
  have ne : C.scaled (C.join i j) i j 0 ≠ 0 := by
    rw [C.scaled_zero f.vertex f.left f.right]
    exact sub_ne_zero.mpr f.split.symm
  have near := (C.scaled_continuous _ _ _).continuousAt.eventually_ne ne
  filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with t ht h₀
  apply Ne.symm
  apply sub_ne_zero.mp
  rw [C.factor f.vertex f.left f.right]
  exact mul_ne_zero (pow_ne_zero _ h₀) ht

theorem eventually_injective :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Function.Injective (C.markings t) := by
  have sep : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j, i ≠ j → C.markings t i ≠ C.markings t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    exact (C.eventually_separated h).mono fun _ e _ => e
  exact sep.mono fun _ h i j e => by_contra fun ne => h i j ne e

end Tree

end LeanK6.Divisibility.Moduli
end
