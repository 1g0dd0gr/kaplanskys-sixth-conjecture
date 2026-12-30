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

public import LeanK6.Rigidity.SphereActions.Principal
public import LeanK6.Rigidity.SphereActions.Loop
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false

/-! §4.1. The braids of the marks modulo the r-th powers of all twists, and
small disks about the values of the coordinates with their logarithms. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo

section Bar
variable {m r : ℕ}

variable (m r) in
/-- The normal subgroup of the r-th powers of the twists. -/
def relators : Subgroup (Disk m) :=
  Subgroup.normalClosure {x | ∃ l t, l+t ≤ m ∧ x = twist m l t ^ r}

instance : (relators m r).Normal := by unfold relators; infer_instance

variable (m r) in
/-- The braids of the marks of a twisted sphere. -/
abbrev Bar := Disk m ⧸ relators m r

theorem twist_relator {l t : ℕ} (h : l+t ≤ m) : twist m l t ^ r ∈ relators m r :=
  Subgroup.subset_normalClosure ⟨l,t,h,rfl⟩

/-- The r-th power of a pure braid acts trivially on the open spheres. -/
theorem still_power [NeZero r] {b : Disk m} (hb : b ∈ ordered m) : b ^ r ∈ still m r := by
  refine mem_still.mpr fun v => Roots.ext fun i j => ?_
  have hr : (windings m (b^r)).right = 1 := ordered_right ((ordered m).pow_mem hb r)
  have pow (n : ℕ) (i j : Fin m) : total (windings m (b^n)).left.toAdd i j =
      n * total (windings m b).left.toAdd i j := by
    induction n with
    | zero =>
      rw [pow_zero,map_one,Nat.cast_zero,zero_mul]
      rfl
    | succ n ih =>
      rw [pow_succ,map_mul,total_mul,ih,ordered_right ((ordered m).pow_mem hb n),inv_one,
        Equiv.Perm.one_apply,Equiv.Perm.one_apply]
      push_cast
      ring
  rw [Roots.smul_w,hr,inv_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply]
  by_cases e : i = j
  · rw [e,v.diag,mul_zero]
  · have even : Even (total (windings m b).left.toAdd i j) := by
      rw [(honest_windings b).symm e,ordered_right hb]
      exact Iff.rfl
    rw [pow,mul_comm (r : ℤ),zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,turn_zpow,
      ite_eq_left even,one_mul]

theorem relators_still [NeZero r] : relators m r ≤ still m r := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨l,t,-,rfl⟩
  exact still_power (twist_pure m l t)

variable (m r) in
/-- The transport of the labels in the twisted group. -/
def bars [NeZero r] : Step (Roots m r) (Bar m r) :=
  (track m r).map (QuotientGroup.mk' (relators m r))

theorem bars_val [NeZero r] (u v : Roots m r) :
    (bars m r).val u v = QuotientGroup.mk' (relators m r) (cross u.conf v.conf) := rfl

/-- The r-fold loop about a cluster is trivial in the twisted group. -/
theorem Bunch.trivial [NeZero r] {L M : Fin m → ℂ} {I : Set (Fin m)} {c : ℂ} (h : Bunch L M I c)
    {H : ℝ → Roots m r} (hH : Continuous H)
    (conf : ∀ θ i j, (H θ).conf.val j - (H θ).conf.val i =
      (h.orbit (r*θ)).val j - (h.orbit (r*θ)).val i)
    {f : ℝ → Bar m r} (hf : (bars m r).Flat H f) : f 0 = f (2*Real.pi) := by
  obtain ⟨g,hg,-⟩ := Step.exists_flat (τ := crossing m) (Roots.conf_continuous.comp hH) (0 : ℝ) 1
  have hg' : (crossing m).Flat (fun θ => h.orbit (r*θ)) g := by
    intro s
    filter_upwards [hg s] with t ht
    rw [ht]
    have e (θ : ℝ) : rank (H θ).conf = rank (h.orbit (r*θ)) := rank_ext fun i j => by rw [conf]
    change g s * cross _ _ = g s * cross _ _
    rw [cross,cross,Function.comp_apply,Function.comp_apply,e,e]
  obtain ⟨g',hg₂,eq⟩ := h.turns (NeZero.ne r) hg'
  obtain ⟨b,l,t,hl,tw⟩ := h.turn hg₂
  have hb : (bars m r).Flat H (QuotientGroup.mk' (relators m r) ∘ g) := by
    intro s
    filter_upwards [hg s] with t ht
    change QuotientGroup.mk' _ (g t) = QuotientGroup.mk' _ (g s) * _
    rw [ht,map_mul]
    rfl
  have k := hf.transport hb 0 (2*Real.pi)
  change _ = (QuotientGroup.mk' (relators m r) (g 0))⁻¹ * QuotientGroup.mk' (relators m r)
    (g (2*Real.pi)) at k
  have one : QuotientGroup.mk' (relators m r) (twist m l t) ^ r = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (twist_relator hl)
  rw [← map_inv,← map_mul,eq,tw,map_pow,map_mul,map_mul,map_inv,conj_pow,one,mul_one,
    mul_inv_cancel] at k
  exact inv_mul_eq_one.mp k

end Bar

/-- A disk about the value of a coordinate, with a convex set of logarithms. -/
structure Disc (t₀ : ℂ) where
  S : Set ℂ
  V : Set ℂ
  openS : IsOpen S
  convex : Convex ℝ S
  openV : IsOpen V
  center : t₀ ∈ V
  exp : ∀ s ∈ S, Complex.exp s ∈ V
  log : ∀ t ∈ V, t ≠ 0 → ∃ s ∈ S, Complex.exp s = t
  inj : t₀ ≠ 0 → ∀ s ∈ S, ∀ s' ∈ S, Complex.exp s = Complex.exp s' → s = s'
  turn : t₀ = 0 → ∀ s ∈ S, ∀ z : ℂ, z.re ≤ 0 → s + z ∈ S
  real : 0 ≤ t₀.re → t₀.im = 0 → ∀ x : ℝ, 0 < x → (x : ℂ) ∈ V → ((Real.log x : ℝ) : ℂ) ∈ S

theorem exists_disc (t₀ : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ d : Disc t₀, d.V ⊆ Metric.ball t₀ ε := by
  by_cases h : t₀ = 0
  · subst h
    refine ⟨{
      S := {s | s.re < Real.log ε}
      V := Metric.ball 0 ε
      openS := isOpen_lt Complex.continuous_re continuous_const
      convex := convex_halfSpace_lt Complex.reLm.isLinear _
      openV := Metric.isOpen_ball
      center := Metric.mem_ball_self hε
      exp := fun s hs => ?_
      log := fun t ht h0 => ⟨Complex.log t,?_,Complex.exp_log h0⟩
      inj := fun q => absurd rfl q
      turn := fun _ s hs z hz => ?_
      real := fun _ _ x hx hV => ?_ },subset_rfl⟩
    · rw [mem_ball_zero_iff,Complex.norm_exp]
      exact (Real.lt_log_iff_exp_lt hε).mp hs
    · change (Complex.log t).re < _
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp ht)
    · change (s+z).re < _
      have hs' : s.re < Real.log ε := hs
      rw [Complex.add_re]
      linarith
    · change ((Real.log x : ℝ) : ℂ).re < _
      rw [Complex.ofReal_re]
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hx.le] at hV
      exact Real.log_lt_log hx hV
  · obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (Complex.continuous_exp.continuousAt.preimage_mem_nhds
      (show Metric.ball t₀ ε ∈ 𝓝 (Complex.exp (Complex.log t₀)) by
        rw [Complex.exp_log h]
        exact Metric.ball_mem_nhds _ hε))
    have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    have close {n : ℤ} (hn : |(n : ℝ) * (2*Real.pi)| < 2) : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hn
      nlinarith [Real.pi_gt_d2]
    refine ⟨{
      S := Metric.ball (Complex.log t₀) (min δ 1)
      V := Complex.exp '' Metric.ball (Complex.log t₀) (min δ 1)
      openS := Metric.isOpen_ball
      convex := convex_ball _ _
      openV := Complex.isOpenMap_exp _ Metric.isOpen_ball
      center := ⟨_,Metric.mem_ball_self hδ',Complex.exp_log h⟩
      exp := fun s hs => ⟨s,hs,rfl⟩
      log := fun t ht _ => ht
      inj := fun _ s hs s' hs' e => ?_
      turn := fun q => absurd q h
      real := fun h₁ h₂ x hx hV => ?_ },?_⟩
    · obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
      have d : ‖s - s'‖ < 2 := by
        have a := mem_ball_iff_norm.mp hs
        have b := mem_ball_iff_norm.mp hs'
        have k := norm_sub_le (s - Complex.log t₀) (s' - Complex.log t₀)
        rw [sub_sub_sub_cancel_right] at k
        linarith [min_le_right δ 1]
      have z : n = 0 := by
        apply close
        have q : s - s' = (((n : ℝ) * (2*Real.pi) : ℝ) : ℂ) * Complex.I := by
          rw [hn]
          push_cast
          ring
        rwa [q,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at d
      rw [hn,z,Int.cast_zero,zero_mul,add_zero]
    · obtain ⟨s,hs,e⟩ := hV
      rw [← Real.exp_log hx,Complex.ofReal_exp] at e
      obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
      have im : (Complex.log t₀).im = 0 := by
        rw [Complex.log_im,Complex.arg_eq_zero_iff]
        exact ⟨h₁,h₂⟩
      have z : n = 0 := by
        apply close
        have a := (Complex.abs_im_le_norm (s - Complex.log t₀)).trans_lt (mem_ball_iff_norm.mp hs)
        have q : (s - Complex.log t₀).im = (n : ℝ) * (2*Real.pi) := by
          rw [Complex.sub_im,im,sub_zero,hn,Complex.add_im,Complex.ofReal_im,zero_add]
          have : (n : ℂ) * (2 * Real.pi * Complex.I) =
              (((n : ℝ) * (2*Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [this,Complex.im_ofReal_mul,Complex.I_im,mul_one]
        rw [q] at a
        linarith [min_le_right δ 1]
      rw [z,Int.cast_zero,zero_mul,add_zero] at hn
      rwa [← hn]
    · rintro _ ⟨s,hs,rfl⟩
      exact sub (Metric.ball_subset_ball (min_le_left _ _) hs)

end LeanK6.PeriodMaps.Spheres
end
