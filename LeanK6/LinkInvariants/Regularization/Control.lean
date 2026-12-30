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

public import LeanK6.LinkInvariants.Regularization.Limits
public import LeanK6.LinkInvariants.AmbientIsotopy.Control

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox Ambient Set Function Filter Topology

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Limits
variable {f g : ℝ → E} {n : ℕ → ℕ} [∀ i, NeZero (n i)] {e : ℕ → ℝ} {s t a b : ℕ → ℝ}
  {v w : ∀ i, Fin (n i) → E} {x κ : ℝ}

theorem drift_limit (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hp : Periodic f 1) (hq : Periodic g 1)
    (hn : Tendsto n atTop atTop) (hv : ∀ i, NearbyFin f (v i)) (hw : ∀ i, NearbyFin g (w i))
    (he : ∀ i, Width (e i))
    (hs : Tendsto s atTop (𝓝 x)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun i => drift f g (curve (v i) (e i)) (curve (w i) (e i)) (s i) (a i))
      atTop (𝓝 0) := by
  have h₁ := (tendsto_curve hf hp hn hv he hs).add (ha.smul (tendsto_curve hg hq hn hw he hs))
  have h₂ := (hf.tendsto.comp hs).add (ha.smul (hg.tendsto.comp hs))
  simpa only [drift, ribbon, comp_apply, sub_self] using h₁.sub h₂

theorem local_drift_bound (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hi : LinearIndependent ℝ ![deriv f x, g x]) (hk : 0 < κ)
    (hp : Periodic f 1) (hq : Periodic g 1)
    (hn : Tendsto n atTop atTop) (hv : ∀ i, NearbyFin f (v i)) (hw : ∀ i, NearbyFin g (w i))
    (he : ∀ i, Width (e i))
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 0)) (a : ℕ → ℝ) :
    ∀ᶠ i in atTop, dist
        (drift f g (curve (v i) (e i)) (curve (w i) (e i)) (s i) (a i))
        (drift f g (curve (v i) (e i)) (curve (w i) (e i)) (t i) (b i)) ≤
      κ * dist (ribbon f g (s i) (a i)) (ribbon f g (t i) (b i)) := by
  have h₁ := (tendsto_secantSlope_source hf hs ht).add
    (hb.smul (tendsto_secantSlope_source hg hs ht))
  have h₂ := (tendsto_slope hf hp hn hv he hs ht).add
    (hb.smul (tendsto_slope hg hq hn hw he hs ht))
  rw [zero_smul, add_zero] at h₁ h₂
  have h₃ := h₂.sub h₁
  have h₄ := hg.continuous.continuousAt.tendsto.comp hs
  have h₅ := (tendsto_curve hg.continuous.continuousAt hq hn hw he hs).sub h₄
  rw [sub_self] at h₃ h₅
  filter_upwards [eventually_pairSum_bound hi hk h₃ h₅ h₁ h₄] with i h
  rw [dist_comm, dist_comm (ribbon f g (s i) _), dist_eq_norm, dist_eq_norm,
    drift_difference f g _ _ (deriv f x) (deriv g x),
    ribbon_difference f g (deriv f x) (deriv g x)]
  exact h (t i - s i, b i - a i)

end Limits

variable {L : C1Link C E} {κ : ℝ}

theorem eventually_bound (F : Framing L) (hk : 0 < κ) (i j : C) :
    ∀ᶠ m : ℕ in atTop, ∀ s t, ∀ n ≥ m, ∀ [NeZero n], ∀ e, Width e →
      ∀ v w : C → Fin n → E,
      (∀ c, NearbyFin (L.curve c) (v c)) → (∀ c, NearbyFin (F.vector c) (w c)) →
      ∀ a b : ℝ, |a| ≤ 1 / m → |b| ≤ 1 / m →
      dist (drift (L.curve i) (F.vector i) (curve (v i) e) (curve (w i) e) s a)
        (drift (L.curve j) (F.vector j) (curve (v j) e) (curve (w j) e) t b) ≤
        κ * dist (ribbon (L.curve i) (F.vector i) s a)
          (ribbon (L.curve j) (F.vector j) t b) := by
  apply eventually_periodic_pairs
  intro m s t x y hm hs ht hbad
  simp only [not_forall, not_le] at hbad
  choose n hmn inst e he v w hv hw a b ha hb hviolate using hbad
  have hn := tendsto_atTop_mono hmn hm
  have ha' := tendsto_of_le_mesh hm ha
  have hb' := tendsto_of_le_mesh hm hb
  let R := fun c => ribbon (L.curve c) (F.vector c)
  let D := fun r c => drift (L.curve c) (F.vector c)
    (curve (v r c) (e r)) (curve (w r c) (e r))
  have bad (r : ℕ) (k : ℤ) :
      κ * dist (R i (Int.fract (s r)) (a r)) (R j (Int.fract (t r) + k) (b r)) <
        dist (D r i (Int.fract (s r)) (a r)) (D r j (Int.fract (t r) + k) (b r)) := by
    simp only [R, D, drift, ribbon,
      periodic_add_int (L.periodic j), periodic_add_int (F.periodic j),
      periodic_add_int (periodic_curve (v r j) (e r)), periodic_add_int (periodic_curve (w r j) (e r)),
      periodic_fract (L.periodic i), periodic_fract (F.periodic i),
      periodic_fract (L.periodic j), periodic_fract (F.periodic j),
      periodic_fract (periodic_curve (v r i) (e r)), periodic_fract (periodic_curve (w r i) (e r)),
      periodic_fract (periodic_curve (v r j) (e r)), periodic_fract (periodic_curve (w r j) (e r))]
    exact hviolate r
  have rl (c : C) (z d : ℕ → ℝ) (p : ℝ) (hz : Tendsto z atTop (𝓝 p))
      (hd : Tendsto d atTop (𝓝 0)) :
      Tendsto (fun r => R c (z r) (d r)) atTop (𝓝 (L.curve c p)) := by
    simpa only [R, ribbon, comp_apply, zero_smul, add_zero] using
      (((L.smooth c).continuous.tendsto p).comp hz).add
        (hd.smul (((F.smooth c).continuous.tendsto p).comp hz))
  have dl (c : C) (z d : ℕ → ℝ) (p : ℝ) (hz : Tendsto z atTop (𝓝 p))
      (hd : Tendsto d atTop (𝓝 0)) :
      Tendsto (fun r => D r c (z r) (d r)) atTop (𝓝 0) :=
    drift_limit (L.smooth c).continuous.continuousAt (F.smooth c).continuous.continuousAt
      (L.periodic c) (F.periodic c) hn (fun r => hv r c) (fun r => hw r c) he hz hd
  have hlim := le_of_tendsto_of_tendsto'
    (((rl i _ a x hs ha').dist (rl j _ b y ht hb')).const_mul κ)
    ((dl i _ a x hs ha').dist (dl j _ b y ht hb'))
    (fun r => by simpa only [Int.cast_zero, add_zero] using (bad r 0).le)
  rw [dist_self] at hlim
  have hxy : L.curve i x = L.curve j y := by
    by_contra he
    exact (mul_pos hk (dist_pos.mpr he)).not_ge hlim
  obtain ⟨rfl, k, hxy⟩ := L.embedded _ _ _ _ hxy
  have ht' := ht.add_const (k : ℝ)
  rw [← hxy] at ht'
  obtain ⟨r, hr⟩ := (local_drift_bound (L.smooth i) (F.smooth i) (F.transverse i x) hk
    (L.periodic i) (F.periodic i) hn (fun r => hv r i) (fun r => hw r i) he hs ht' hb' a).exists
  exact (bad r k).not_ge hr

theorem exists_smooth_control [Finite C] (F : Framing L) (hk : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded L.curve F.vector δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ e, Width e → ∀ v w : C → Fin n → E,
      (∀ c, NearbyFin (L.curve c) (v c)) → (∀ c, NearbyFin (F.vector c) (w c)) →
      RelativeBound κ (onBands δ L.curve F.vector)
        (onBands δ (fun i => curve (v i) e) (fun i => curve (w i) e)) := by
  obtain ⟨ρ, hr, he⟩ := F.embedded_ribbon
  have h := eventually_all.mpr (fun i => eventually_all.mpr (eventually_bound F hk i))
  obtain ⟨m, hm, hp⟩ := (h.and (eventually_gt_atTop 0)).exists
  let δ := min ρ (1 / (m : ℝ))
  refine ⟨δ, lt_min hr (by positivity), ?_, ?_⟩
  · exact fun i j s t a b ha hb => he i j s t a b
      (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  filter_upwards [eventually_ge_atTop m] with n hn inst e he v w hv hw
  rintro ⟨⟨i, x⟩, a⟩ ⟨⟨j, y⟩, b⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  simp only [onBands_coe L.periodic F.periodic,
    onBands_coe (fun i => periodic_curve (v i) e) (fun i => periodic_curve (w i) e)]
  exact hm i j s t n hn e he v w hv hw
    a b ((abs_le.mpr a.2).trans (min_le_right _ _)) ((abs_le.mpr b.2).trans (min_le_right _ _))

end LeanK6.Divisibility.Regularization
