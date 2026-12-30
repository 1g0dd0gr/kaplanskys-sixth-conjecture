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

public import LeanK6.LinkInvariants.AmbientIsotopy.Displacement
public import LeanK6.LinkInvariants.SmoothApproximation.Circles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox.Ambient
open Set Function Filter Topology

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : C1Link C E} {κ : ℝ}

theorem eventually_drift_pair (F : Framing L) (hk : 0 < κ) (i j : C) :
    ∀ᶠ m : ℕ in atTop, ∀ s t, ∀ n ≥ m, ∀ v w : C → ℤ → E,
      (∀ c, Periodic (v c) (n : ℤ)) → (∀ c, Periodic (w c) (n : ℤ)) →
      (∀ c, Nearby (L.curve c) n (v c)) → (∀ c, Nearby (F.vector c) n (w c)) →
      ∀ a b : ℝ, |a| ≤ 1 / m → |b| ≤ 1 / m →
      dist (drift (L.curve i) (F.vector i) (polygon (v i) n) (polygon (w i) n) s a)
        (drift (L.curve j) (F.vector j) (polygon (v j) n) (polygon (w j) n) t b) ≤
        κ * dist (ribbon (L.curve i) (F.vector i) s a)
          (ribbon (L.curve j) (F.vector j) t b) := by
  apply eventually_periodic_pairs
  intro m s t x y hm hs ht hbad
  simp only [not_forall, not_le] at hbad
  choose n hmn v w hp hq hv hw a b ha hb hviolate using hbad
  have hn := tendsto_atTop_mono hmn hm
  have ha' := tendsto_of_le_mesh hm ha
  have hb' := tendsto_of_le_mesh hm hb
  let R := fun c => ribbon (L.curve c) (F.vector c)
  let D := fun r c => drift (L.curve c) (F.vector c)
    (polygon (v r c) (n r)) (polygon (w r c) (n r))
  have bad (r : ℕ) (k : ℤ) :
      κ * dist (R i (Int.fract (s r)) (a r)) (R j (Int.fract (t r) + k) (b r)) <
        dist (D r i (Int.fract (s r)) (a r)) (D r j (Int.fract (t r) + k) (b r)) := by
    simp only [R, D, drift, ribbon,
      periodic_add_int (L.periodic j), periodic_add_int (F.periodic j),
      periodic_add_int (periodic_polygon (hp r j)), periodic_add_int (periodic_polygon (hq r j)),
      periodic_fract (L.periodic i), periodic_fract (F.periodic i),
      periodic_fract (L.periodic j), periodic_fract (F.periodic j),
      periodic_fract (periodic_polygon (hp r i)), periodic_fract (periodic_polygon (hq r i)),
      periodic_fract (periodic_polygon (hp r j)), periodic_fract (periodic_polygon (hq r j))]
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
    tendsto_drift (L.smooth c).continuous.continuousAt (F.smooth c).continuous.continuousAt
      hn (Eventually.of_forall fun r => hv r c) (Eventually.of_forall fun r => hw r c) hz hd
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
  obtain ⟨r, hr⟩ := (near_drift_bound (L.smooth i) (F.smooth i) (F.transverse i x) hk hn
    (Eventually.of_forall fun r => hv r i) (Eventually.of_forall fun r => hw r i) hs ht' hb' a).exists
  exact (bad r k).not_ge hr

def RelativeBound {D : Type*} (κ : ℝ) (X Y : D → E) : Prop :=
  ∀ p q, dist (Y p - X p) (Y q - X q) ≤ κ * dist (X p) (X q)

theorem exists_control [Finite C] (F : Framing L) (hk : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded L.curve F.vector δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E,
      (∀ c, NearbyFin (L.curve c) (v c)) → (∀ c, NearbyFin (F.vector c) (w c)) →
      RelativeBound κ (onBands δ L.curve F.vector)
        (onBands δ (fun i => polygonFin (v i)) (fun i => polygonFin (w i))) := by
  obtain ⟨ρ, hr, he⟩ := F.embedded_ribbon
  have h := eventually_all.mpr (fun i => eventually_all.mpr (eventually_drift_pair F hk i))
  obtain ⟨m, hm, hp⟩ := (h.and (eventually_gt_atTop 0)).exists
  let δ := min ρ (1 / (m : ℝ))
  refine ⟨δ, lt_min hr (by positivity), ?_, ?_⟩
  · exact fun i j s t a b ha hb => he i j s t a b
      (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  filter_upwards [eventually_ge_atTop m] with n hn inst v w hv hw
  rintro ⟨⟨i, x⟩, a⟩ ⟨⟨j, y⟩, b⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  simp only [onBands_coe L.periodic F.periodic,
    onBands_coe (fun i => periodic_polygonFin (v i)) (fun i => periodic_polygonFin (w i))]
  exact hm i j s t n hn (fun c => repeatVertices (v c)) (fun c => repeatVertices (w c))
    (fun _ => periodic_repeatVertices _) (fun _ => periodic_repeatVertices _)
    (fun c => (hv c).nearby (L.periodic c)) (fun c => (hw c).nearby (F.periodic c))
    a b ((abs_le.mpr a.2).trans (min_le_right _ _)) ((abs_le.mpr b.2).trans (min_le_right _ _))

end LeanK6.Divisibility.LinkApprox.Ambient
