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

public import LeanK6.LinkInvariants.SmoothApproximation.Limits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

theorem eventually_periodic_pairs {P : ℕ → ℝ → ℝ → Prop}
    (h : ∀ (n : ℕ → ℕ) (s t : ℕ → ℝ) (x y : ℝ), Tendsto n atTop atTop →
      Tendsto (fun m => Int.fract (s m)) atTop (𝓝 x) →
      Tendsto (fun m => Int.fract (t m)) atTop (𝓝 y) →
      (∀ m, ¬ P (n m) (s m) (t m)) → False) :
    ∀ᶠ n in atTop, ∀ s t, P n s t := by
  by_contra hbad
  obtain ⟨n, hn, hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hbad)
  simp only [not_forall] at hb
  choose s t hst using hb
  let K := Icc (0 : ℝ) 1
  have hK : IsCompact (K ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have hf (z : ℝ) : Int.fract z ∈ K := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨⟨x,y⟩, _, φ, hφ, hs⟩ :=
    hK.tendsto_subseq (x := fun m => (Int.fract (s m), Int.fract (t m)))
      (fun _ => ⟨hf _, hf _⟩)
  rw [nhds_prod_eq] at hs
  exact h (n ∘ φ) (s ∘ φ) (t ∘ φ) x y (hn.comp hφ.tendsto_atTop)
    hs.fst hs.snd (fun m => hst (φ m))

theorem lift_eq_of_fract {s t : ℝ} {k : ℤ} (h : Int.fract s = Int.fract t + k) :
    ∃ j : ℤ, s = t + j := by
  refine ⟨k + ⌊s⌋ - ⌊t⌋, ?_⟩
  rw [Int.cast_sub, Int.cast_add]
  linarith only [h, Int.fract_add_floor s, Int.fract_add_floor t]

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace C1Link

theorem eventually_embeddedPair (L : C1Link C E) (i j : C) :
    ∀ᶠ n : ℕ in atTop, ∀ s t, ∀ v : C → ℤ → E,
      (∀ c, Periodic (v c) (n : ℤ)) → (∀ c, Nearby (L.curve c) n (v c)) →
      ∀ u ∈ Icc (0 : ℝ) 1,
        deformTo (L.curve i) n (v i) u s = deformTo (L.curve j) n (v j) u t →
        i = j ∧ ∃ k : ℤ, s = t + k := by
  apply eventually_periodic_pairs
  intro n s t x y hn hs ht hb
  simp only [not_forall] at hb
  choose v hp hv u hu he hne using hb
  let D := fun m c => deformTo (L.curve c) (n m) (v m c) (u m)
  have hd (m : ℕ) (c : C) : Periodic (D m c) 1 :=
    periodic_deformTo (L.periodic c) (hp m c) (u m)
  have lim (c : C) (z : ℕ → ℝ) (p : ℝ) (hz : Tendsto z atTop (𝓝 p)) :
      Tendsto (fun m => D m c (z m)) atTop (𝓝 (L.curve c p)) :=
    tendsto_deformTo (L.smooth c).continuous.continuousAt hn
      (Eventually.of_forall fun m => hv m c) (Eventually.of_forall hu) hz
  have eq (m : ℕ) : D m i (Int.fract (s m)) = D m j (Int.fract (t m)) := by
    rw [periodic_fract (hd m i), periodic_fract (hd m j)]
    exact he m
  have hxy := tendsto_nhds_unique_of_eventuallyEq
    (lim i _ x hs) (lim j _ y ht) (Eventually.of_forall eq)
  obtain ⟨rfl, k, hk⟩ := L.embedded _ _ _ _ hxy
  have ht' := ht.add_const (k : ℝ)
  rw [← hk] at ht'
  have hneq (m : ℕ) : Int.fract (s m) ≠ Int.fract (t m) + (k : ℝ) :=
    fun h => hne m ⟨rfl, lift_eq_of_fract h⟩
  have hsl := tendsto_deformTo_slope (L.smooth i) hn (Eventually.of_forall fun m => hv m i)
    (Eventually.of_forall hu) hs ht' (Eventually.of_forall hneq)
  obtain ⟨m, hm⟩ := (hsl.eventually_ne (L.immersed i x)).exists
  apply hm
  change slope (D m i) _ _ = _
  rw [slope_def_module, periodic_add_int (hd m i), eq m, sub_self, smul_zero]

theorem eventually_embeddedTo [Finite C] (L : C1Link C E) :
    ∀ᶠ n : ℕ in atTop, ∀ v : C → ℤ → E,
      (∀ c, Periodic (v c) (n : ℤ)) → (∀ c, Nearby (L.curve c) n (v c)) →
      ∀ u ∈ Icc (0 : ℝ) 1, Embedded (fun i => deformTo (L.curve i) n (v i) u) := by
  have h := eventually_all.mpr (fun i => eventually_all.mpr (L.eventually_embeddedPair i))
  filter_upwards [h] with n hn v hp hv u hu i j s t
  exact hn i j s t v hp hv u hu

theorem eventually_embedded [Finite C] (L : C1Link C E) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, Embedded (fun i => deform (L.curve i) n u) := by
  filter_upwards [L.eventually_embeddedTo] with n hn
  exact hn (fun i => samples (L.curve i) n) (fun i => periodic_samples (L.periodic i) n)
    (fun i => samples_nearby _ _)

theorem eventually_secant [Finite C] (L : C1Link C E) :
    ∀ᶠ n : ℕ in atTop, Embedded (fun i => secant (L.curve i) n) := by
  filter_upwards [L.eventually_embedded] with n hn
  simpa only [deform_one] using hn 1 ⟨zero_le_one, le_rfl⟩

end C1Link

end LeanK6.Divisibility.LinkApprox
