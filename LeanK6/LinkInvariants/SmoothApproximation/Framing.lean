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

public import LeanK6.LinkInvariants.SmoothApproximation.Ribbon

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : C1Link C E}

namespace Framing

theorem eventually_ribbonPair (F : Framing L) (i j : C) :
    ∀ᶠ m : ℕ in atTop, ∀ s t, ∀ n ≥ m, ∀ v w : C → ℤ → E,
      (∀ c, Periodic (v c) (n : ℤ)) → (∀ c, Periodic (w c) (n : ℤ)) →
      (∀ c, Nearby (L.curve c) n (v c)) → (∀ c, Nearby (F.vector c) n (w c)) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, |a| ≤ 1 / m → |b| ≤ 1 / m →
        ribbon (deformTo (L.curve i) n (v i) u) (deformTo (F.vector i) n (w i) u) s a =
          ribbon (deformTo (L.curve j) n (v j) u) (deformTo (F.vector j) n (w j) u) t b →
        i = j ∧ (∃ k : ℤ, s = t + k) ∧ a = b := by
  apply eventually_periodic_pairs
  intro m s t x y hm hs ht hbad
  simp only [not_forall] at hbad
  choose n hmn v w hp hq hv hw u hu a b ha hb he hne using hbad
  have hn := tendsto_atTop_mono hmn hm
  have ha' := tendsto_of_le_mesh hm ha
  have hb' := tendsto_of_le_mesh hm hb
  let P := fun r c => deformTo (L.curve c) (n r) (v r c) (u r)
  let Q := fun r c => deformTo (F.vector c) (n r) (w r c) (u r)
  have hP (r : ℕ) (c : C) : Periodic (P r c) 1 :=
    periodic_deformTo (L.periodic c) (hp r c) (u r)
  have hQ (r : ℕ) (c : C) : Periodic (Q r c) 1 :=
    periodic_deformTo (F.periodic c) (hq r c) (u r)
  have lim (c : C) (z d : ℕ → ℝ) (p : ℝ) (hz : Tendsto z atTop (𝓝 p))
      (hd : Tendsto d atTop (𝓝 0)) :
      Tendsto (fun r => ribbon (P r c) (Q r c) (z r) (d r)) atTop (𝓝 (L.curve c p)) :=
    tendsto_ribbon_deformTo (L.smooth c).continuous.continuousAt
      (F.smooth c).continuous.continuousAt hn (Eventually.of_forall fun r => hv r c)
      (Eventually.of_forall fun r => hw r c) (Eventually.of_forall hu) hz hd
  have eq (r : ℕ) : ribbon (P r i) (Q r i) (Int.fract (s r)) (a r) =
      ribbon (P r j) (Q r j) (Int.fract (t r)) (b r) := by
    unfold ribbon
    rw [periodic_fract (hP r i), periodic_fract (hQ r i),
      periodic_fract (hP r j), periodic_fract (hQ r j)]
    exact he r
  have hxy := tendsto_nhds_unique_of_eventuallyEq
    (lim i _ a x hs ha') (lim j _ b y ht hb') (Eventually.of_forall eq)
  obtain ⟨rfl, k, hk⟩ := L.embedded _ _ _ _ hxy
  have ht' := ht.add_const (k : ℝ)
  rw [← hk] at ht'
  refine no_local_ribbon_collision (L.smooth i) (F.smooth i) (F.transverse i x) hn
    (Eventually.of_forall fun r => hv r i) (Eventually.of_forall fun r => hw r i)
    (Eventually.of_forall hu) hs ht' (a := a) hb' ?_ ?_
  · intro r
    change ribbon (P r i) (Q r i) _ _ = ribbon (P r i) (Q r i) _ _
    rw [eq r, ribbon, ribbon, periodic_add_int (hP r i), periodic_add_int (hQ r i)]
  · exact fun r h => hne r ⟨rfl, lift_eq_of_fract h.1, h.2⟩

theorem exists_radius [Finite C] (F : Framing L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ v w : C → ℤ → E,
      (∀ c, Periodic (v c) (n : ℤ)) → (∀ c, Periodic (w c) (n : ℤ)) →
      (∀ c, Nearby (L.curve c) n (v c)) → (∀ c, Nearby (F.vector c) n (w c)) →
      ∀ u ∈ Icc (0 : ℝ) 1, RibbonEmbedded
        (fun i => deformTo (L.curve i) n (v i) u)
        (fun i => deformTo (F.vector i) n (w i) u) δ := by
  have h := eventually_all.mpr (fun i => eventually_all.mpr (F.eventually_ribbonPair i))
  obtain ⟨m, hm, hp⟩ := (h.and (eventually_gt_atTop 0)).exists
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn v w hv hw h₁ h₂ u hu i j s t
  exact hm i j s t n hn v w hv hw h₁ h₂ u hu

theorem exists_radiusFin [Finite C] (F : Framing L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E,
      (∀ c, NearbyFin (L.curve c) (v c)) → (∀ c, NearbyFin (F.vector c) (w c)) →
      ∀ u ∈ Icc (0 : ℝ) 1, RibbonEmbedded
        (fun i => deformFin (L.curve i) (v i) u)
        (fun i => deformFin (F.vector i) (w i) u) δ := by
  obtain ⟨δ, hd, h⟩ := F.exists_radius
  refine ⟨δ, hd, ?_⟩
  filter_upwards [h] with n hn inst v w hv hw
  exact hn (fun i => repeatVertices (v i)) (fun i => repeatVertices (w i))
    (fun _ => periodic_repeatVertices _) (fun _ => periodic_repeatVertices _)
    (fun i => (hv i).nearby (L.periodic i)) (fun i => (hw i).nearby (F.periodic i))

theorem exists_radius_secant [Finite C] (F : Framing L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, RibbonEmbedded
      (fun i => deform (L.curve i) n u) (fun i => deform (F.vector i) n u) δ := by
  obtain ⟨δ, hd, h⟩ := F.exists_radius
  refine ⟨δ, hd, ?_⟩
  filter_upwards [h] with n hn
  exact hn (fun i => samples (L.curve i) n) (fun i => samples (F.vector i) n)
    (fun i => periodic_samples (L.periodic i) n) (fun i => periodic_samples (F.periodic i) n)
    (fun _ => samples_nearby _ _) (fun _ => samples_nearby _ _)

theorem embedded_ribbon [Finite C] (F : Framing L) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded L.curve F.vector δ := by
  obtain ⟨δ, hd, h⟩ := F.exists_radius_secant
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨δ, hd, by simpa only [deform_zero] using hn 0 ⟨le_rfl, zero_le_one⟩⟩

end Framing

end LeanK6.Divisibility.LinkApprox
