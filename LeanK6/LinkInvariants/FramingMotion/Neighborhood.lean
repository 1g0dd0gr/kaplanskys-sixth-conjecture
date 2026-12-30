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

public import LeanK6.LinkInvariants.FramingMotion.Stable

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

local notation "J" => unitInterval

variable {n : ℕ} [NeZero n] {v w : Fin n → E3}
variable {V : J → Fin n → E3} {W : J → ℝ → E3}

theorem Motion.change_stable (h : Motion (fun u => roundedDirection (V u)) W)
    (hv : Continuous V) (hs : ∀ u, Stable v (V u)) (hu : Unfolded v)
    (hr₀ : ProjectedRegular (V 0)) (hr₁ : ProjectedRegular (V 1)) :
    correction (roundedDirection (V 1)) (W 1) - correction (roundedDirection (V 0)) (W 0) =
      ∑ k, (relativeTurn v (V 0) k - relativeTurn v (V 1) k) := by
  have ha (k : Fin n) (he : extremum (V 0) k) :
      (∀ u, horizontalAt (V u) k 2 ≠ 0) ∨ (∀ u, horizontalAt (V u) k 0 ≠ 0) := by
    have hi := ((hs 0).extremum k).mpr he
    have hne (j : Fin 3) (hj : slopeGap v k j ≠ 0) (u : J) : horizontalAt (V u) k j ≠ 0 :=
      horizontalAt_ne_of_gap (hs u).noFlat (((hs u).extremum k).mp hi) ((hs u).slopes k j hj).ne
    exact (hu k hi).elim (fun e => .inr (hne _ e)) (fun e => .inl (hne _ e))
  rw [h.change_signed hv (fun u => (hs u).noFlat) hr₀ hr₁ ha]
  exact Finset.sum_congr rfl (fun k _ => turn_relative (hs _) (hs _) hu hr₀ hr₁ k)

theorem eventually_sameSign {X : Type*} [TopologicalSpace X] {a : X} {f : X → ℝ}
    (hf : ContinuousAt f a) (hne : f a ≠ 0) : ∀ᶠ b in 𝓝 a, SameSign (f a) (f b) :=
  tendsto_const_nhds.eventually_lt (tendsto_const_nhds.mul hf.tendsto) (mul_self_pos.mpr hne)

theorem continuous_velocity_apply (i : Fin n) (j : Fin 3) :
    Continuous (fun v : Fin n → E3 => velocity v i j) := by
  unfold velocity edgeVector
  fun_prop

theorem continuousAt_slopeGap (hf : NoFlat v) (i : Fin n) (j : Fin 3) :
    ContinuousAt (fun w => slopeGap w i j) v := by
  have h (k : Fin n) :=
    (continuous_velocity_apply k j).continuousAt.div₀ (continuous_velocity_apply k 1).continuousAt
      (hf.ne k)
  exact (h i).sub (h (i-1))

theorem eventually_stable (hf : NoFlat v) : ∀ᶠ (u : Fin n → E3) in 𝓝 v, Stable v u := by
  have hy : ∀ᶠ (u : Fin n → E3) in 𝓝 v, ∀ k, SameSign (velocity v k 1) (velocity u k 1) :=
    eventually_all.mpr fun k => eventually_sameSign (continuous_velocity_apply k 1).continuousAt
      (hf.ne k)
  have hs : ∀ᶠ (u : Fin n → E3) in 𝓝 v, ∀ k j, slopeGap v k j ≠ 0 → SameSign (slopeGap v k j) (slopeGap u k j) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro j
    by_cases h : slopeGap v k j = 0
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    exact (eventually_sameSign (continuousAt_slopeGap hf k j) h).mono (fun _ hx _ => hx)
  exact (hy.and hs).mono (fun _ e => ⟨e.1,e.2⟩)

theorem eventually_transverse
    (ht : ∀ t, LinearIndependent ℝ ![roundedDirection v t,roundedField w t]) :
    ∀ᶠ p in 𝓝 (v,w), ∀ t, LinearIndependent ℝ ![roundedDirection p.1 t,roundedField p.2 t] := by
  let P (p : (Fin n → E3) × (Fin n → E3)) (t : ℝ) :=
    LinearIndependent ℝ ![roundedDirection p.1 t,roundedField p.2 t]
  have h : ∀ᶠ p in 𝓝 (v,w), ∀ t ∈ Icc (0 : ℝ) 1, P p t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact transverse_eventually (ht t)
      ((continuous_direction (V := fun p : (Fin n → E3) × (Fin n → E3) => p.1)
        continuous_fst).tendsto ((v,w),t))
      ((continuous_field (V := fun p : (Fin n → E3) × (Fin n → E3) => p.2)
        continuous_snd).tendsto ((v,w),t))
  filter_upwards [h] with p hp t
  have hz := hp (Int.fract t) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  unfold P at hz
  rwa [periodic_fract (periodic_roundedDirection _),periodic_fract (periodic_roundedField _)] at hz

def localNumber (v a b : Fin n → E3) : ℤ :=
  correction (roundedDirection a) (roundedField b) + ∑ k, relativeTurn v a k

theorem local_constant (hf : NoFlat v)
    (ht : ∀ t, LinearIndependent ℝ ![roundedDirection v t,roundedField w t]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b a' b' : Fin n → E3,
      dist a v < δ → dist b w < δ → dist a' v < δ → dist b' w < δ →
      ProjectedRegular a → ProjectedRegular a' → localNumber v a b = localNumber v a' b' := by
  have h : ∀ᶠ p in 𝓝 (v,w), Stable v p.1 ∧
      ∀ t, LinearIndependent ℝ ![roundedDirection p.1 t,roundedField p.2 t] :=
    ((continuous_fst.tendsto (v,w)).eventually (eventually_stable hf)).and
      (eventually_transverse ht)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,fun a b a' b' ha hb ha' hb' hr hr' => ?_⟩
  let M (u : J) := blend (a,b) (a',b') (u : ℝ)
  have hc : Continuous M := by unfold M blend; fun_prop
  have hm (u : J) : dist (M u) (v,w) < δ :=
    convex_ball (v,w) δ (show (a,b) ∈ Metric.ball (v,w) δ from
      Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt ha hb))
      (show (a',b') ∈ Metric.ball (v,w) δ from
        Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt ha' hb'))
      (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel _ _)
  have hM := rounded_motion hc.fst hc.snd (fun u => (hd (hm u)).2)
  have h₀ : M 0 = (a,b) := by simp [M]
  have h₁ : M 1 = (a',b') := by simp [M]
  have hi := hM.change_stable hc.fst (fun u => (hd (hm u)).1) (unfolded_of_transverse hf ht)
    (by simpa only [h₀] using hr) (by simpa only [h₁] using hr')
  simp only [h₀,h₁,Finset.sum_sub_distrib] at hi
  unfold localNumber
  omega

end LeanK6.Divisibility.FramingMotion
