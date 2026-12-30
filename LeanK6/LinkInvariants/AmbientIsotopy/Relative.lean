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

namespace LeanK6.Divisibility.LinkApprox.Ambient
open Set Function Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pairSum (p : ℝ × ℝ) (d e : E) : E := p.1 • d + p.2 • e

theorem pairSum_ne_zero {d e : E} (hi : LinearIndependent ℝ ![d, e])
    {p : ℝ × ℝ} (hp : p ∈ sphere 0 1) : pairSum p d e ≠ 0 := by
  intro he
  have hh : ∑ i : Fin 2, ![p.1, p.2] i • ![d, e] i = 0 := by
    rw [Fin.sum_univ_two]
    exact he
  have hz := Fintype.linearIndependent_iff.mp hi _ hh
  have hp₀ : p = 0 := Prod.ext (hz 0) (hz 1)
  simp [hp₀] at hp

theorem pairSum_unit_violation {A B D G : E} {κ : ℝ} {p : ℝ × ℝ}
    (h : ¬ ‖pairSum p A B‖ ≤ κ * ‖pairSum p D G‖) :
    ∃ q ∈ sphere (0 : ℝ × ℝ) 1, κ * ‖pairSum q D G‖ < ‖pairSum q A B‖ := by
  have hp : p ≠ 0 := by
    intro he
    simp [pairSum, he] at h
  have hn := norm_pos_iff.mpr hp
  let r := ‖p‖⁻¹
  have hr : 0 < r := inv_pos.mpr hn
  refine ⟨r • p, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ hn.ne'
  · have scale (x y : E) : ‖pairSum (r • p) x y‖ = r * ‖pairSum p x y‖ := by
      have hh : pairSum (r • p) x y = r • pairSum p x y := by
        rw [pairSum, Prod.smul_fst, Prod.smul_snd, pairSum, smul_add,
          smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
      rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [scale, scale, mul_left_comm]
    exact mul_lt_mul_of_pos_left (not_le.mp h) hr

theorem eventually_pairSum_bound {A B D G : ℕ → E} {κ : ℝ} {d e : E}
    (hi : LinearIndependent ℝ ![d, e]) (hk : 0 < κ)
    (ha : Tendsto A atTop (𝓝 0)) (hb : Tendsto B atTop (𝓝 0))
    (hd : Tendsto D atTop (𝓝 d)) (hg : Tendsto G atTop (𝓝 e)) :
    ∀ᶠ i in atTop, ∀ p, ‖pairSum p (A i) (B i)‖ ≤ κ * ‖pairSum p (D i) (G i)‖ := by
  by_contra hh
  obtain ⟨n, hn, hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hh)
  simp only [not_forall] at hbad
  choose p hp using hbad
  choose q hq he using fun i => pairSum_unit_violation (hp i)
  obtain ⟨z, hz, φ, hφ, ht⟩ := (isCompact_sphere _ _).tendsto_subseq hq
  rw [nhds_prod_eq] at ht
  have hs := hn.comp hφ.tendsto_atTop
  have h₁ := (ht.fst.smul (hd.comp hs)).add (ht.snd.smul (hg.comp hs))
  have h₂ := (ht.fst.smul (ha.comp hs)).add (ht.snd.smul (hb.comp hs))
  have hle := le_of_tendsto_of_tendsto' (h₁.norm.const_mul κ) h₂.norm
    (fun i => (he (φ i)).le)
  rw [smul_zero, smul_zero, add_zero, norm_zero] at hle
  exact (mul_pos hk (norm_pos_iff.mpr (pairSum_ne_zero hi hz))).not_ge hle

def secantSlope (f : ℝ → E) (d : E) (s t : ℝ) : E :=
  if s = t then d else slope f s t

theorem smul_secantSlope (f : ℝ → E) (d : E) (s t : ℝ) :
    (t - s) • secantSlope f d s t = f t - f s := by
  by_cases he : s = t
  · simp [he]
  rw [secantSlope, ite_eq_right he, slope_def_module, smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm he))]

variable {f g : ℝ → E} {n : ℕ → ℕ} {s t u : ℕ → ℝ}
  {v w : ℕ → ℤ → E} {x : ℝ}

theorem tendsto_secantSlope (hf : ContDiff ℝ 1 f) (hn : Tendsto n atTop atTop)
    (hv : ∀ᶠ i in atTop, Nearby f (n i) (v i)) (hu : ∀ᶠ i in atTop, u i ∈ Icc (0 : ℝ) 1)
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun i => secantSlope (deformTo f (n i) (v i) (u i)) (deriv f x) (s i) (t i))
      atTop (𝓝 (deriv f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_deformTo_bound hf hn hv hu hs ht (half_pos he),
    eventually_deformTo_bound hf hn hv hu ht hs (half_pos he)] with i hi hj
  unfold secantSlope
  split
  · rwa [dist_self]
  · rename_i hne
    apply lt_of_le_of_lt _ (half_lt_self he)
    rcases lt_or_gt_of_ne hne with hl | hg
    · exact SlopeBound.dist_slope hl (hi hl.le)
    · rw [slope_comm]
      exact SlopeBound.dist_slope hg (hj hg.le)

theorem tendsto_secantSlope_source (hf : ContDiff ℝ 1 f)
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun i => secantSlope f (deriv f x) (s i) (t i)) atTop (𝓝 (deriv f x)) := by
  simpa only [deformTo_zero] using tendsto_secantSlope hf (n := id) (v := samples f)
    tendsto_id (Eventually.of_forall fun i => samples_nearby f i)
    (u := fun _ => 0) (Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩) hs ht

theorem tendsto_secantSlope_polygon (hf : ContDiff ℝ 1 f) (hn : Tendsto n atTop atTop)
    (hv : ∀ᶠ i in atTop, Nearby f (n i) (v i))
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun i => secantSlope (polygon (v i) (n i)) (deriv f x) (s i) (t i))
      atTop (𝓝 (deriv f x)) := by
  simpa only [deformTo_one] using tendsto_secantSlope hf hn hv
    (u := fun _ => 1) (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) hs ht

end LeanK6.Divisibility.LinkApprox.Ambient
