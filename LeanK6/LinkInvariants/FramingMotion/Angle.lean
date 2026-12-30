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

public import LeanK6.LinkInvariants.FramingMotion.General

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function
open scoped ComplexConjugate

local notation "J" => unitInterval

def phase (d : E3) := pair (d 0) (d 2)

def halfTurn (θ : ℝ) : ℤ := ⌊(θ + Real.pi / 2) / Real.pi⌋

variable {d : E3} {p : ℂ}

theorem exp_ratio (he : Complex.exp p = phase d) :
    Complex.exp (p - conj p) = horizontalRatio d := by
  rw [Complex.exp_sub,Complex.exp_conj,he]
  simp [phase,horizontalRatio,pair]

theorem principalRatio_im (hd : Nonvertical d) (hy : d 1 = 0) :
    |(principalRatio d).im| < Real.pi := by
  have h (s : ℝ) : |(Complex.log (hemiCut s d)).im| < Real.pi / 2 := by
    rw [Complex.log_im,Complex.abs_arg_lt_pi_div_two_iff]
    exact Or.inl (by simpa [hemiCut,hy] using (show 0 < xySq d from hd))
  rw [principalRatio,Complex.sub_im]
  exact (abs_sub _ _).trans_lt (by linarith [h (-1),h 1])

theorem halfTurn_formula (hd : Nonvertical d) (hy : d 1 = 0) (he : Complex.exp p = phase d) :
    (p - conj p) - principalRatio d = logTurn (halfTurn p.im) := by
  have hz : Complex.exp ((p - conj p) - principalRatio d) = 1 := by
    rw [Complex.exp_sub,exp_ratio he,exp_principalRatio hd hy,
      div_self (horizontalRatio_ne hd.ne_zero hy)]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hz
  have hi := congrArg Complex.im hk
  simp at hi
  have heq : halfTurn p.im = k := by
    have ha := abs_lt.mp (principalRatio_im hd hy)
    rw [halfTurn,Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ Real.pi_pos]
      linarith
    · rw [div_lt_iff₀ Real.pi_pos]
      linarith
  rw [heq]
  exact hk

variable {D : J → E3} {L : J → ℂ}

theorem continuous_phase (hd : Continuous D) : Continuous (fun u => phase (D u)) := by
  unfold phase pair
  fun_prop

theorem poleIndex_eq_halfTurn (hd : Continuous D) (hn : ∀ u, D u ≠ 0)
    (hy : ∀ u, D u 1 = 0) (h₀ : Nonvertical (D 0)) (h₁ : Nonvertical (D 1))
    (hl : Continuous L) (he : ∀ u, Complex.exp (L u) = phase (D u)) :
    poleIndex D = halfTurn (L 1).im - halfTurn (L 0).im := by
  apply logTurn_injective
  rw [logTurn_poleIndex hd hn hy h₀ h₁, pathDelta_eq (p := fun u => L u - conj (L u))
      (hl.sub hl.conj) (fun u => exp_ratio (he u)),
    show ∀ a b, logTurn (a-b) = logTurn a - logTurn b by intros; simp [logTurn,sub_mul],
    ← halfTurn_formula h₁ (hy 1) (he 1), ← halfTurn_formula h₀ (hy 0) (he 0)]
  abel

theorem poleIndex_angle (hd : Continuous D) (hn : ∀ u, D u ≠ 0)
    (hy : ∀ u, D u 1 = 0) (h₀ : Nonvertical (D 0)) (h₁ : Nonvertical (D 1)) :
    ∃ θ : J → ℝ, Continuous θ ∧
      (∀ u, D u 0 = ‖D u‖ * Real.cos (θ u) ∧ D u 2 = ‖D u‖ * Real.sin (θ u)) ∧
      poleIndex D = halfTurn (θ 1) - halfTurn (θ 0) := by
  obtain ⟨L,hl,he⟩ := path_lift (continuous_phase hd)
    (fun u => (horizontal_pairs_ne (hn u) (hy u)).1)
  refine ⟨fun u => (L u).im, by fun_prop,fun u => ?_,
    poleIndex_eq_halfTurn hd hn hy h₀ h₁ hl he⟩
  have hr : Real.exp (L u).re = ‖D u‖ := by
    rw [← Complex.norm_exp,he]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_E3,Complex.sq_norm,Complex.normSq_apply]
    simp [phase,xySq,hy,sq]
  have hx := congrArg Complex.re (he u)
  have hz := congrArg Complex.im (he u)
  rw [Complex.exp_re,hr,phase,pair_re] at hx
  rw [Complex.exp_im,hr,phase,pair_im] at hz
  exact ⟨hx.symm,hz.symm⟩

theorem poleIndex_zero (hd : Continuous D) (hy : ∀ u, D u 1 = 0)
    (hx : ∀ u, Nonvertical (D u)) : poleIndex D = 0 := by
  have hc (s : ℝ) : Continuous (fun u => Complex.log (hemiCut s (D u))) :=
    ((continuous_hemiCut s).comp hd).clog (fun u => hemiCut_mem (hx u) (by simp [hy]))
  have hl : Continuous (fun u => principalRatio (D u)) := (hc _).sub (hc _)
  apply logTurn_injective
  rw [logTurn_poleIndex hd (fun u => (hx u).ne_zero) hy (hx _) (hx _),
    pathDelta_eq hl (fun u => exp_principalRatio (hx u) (hy u)),show logTurn 0 = 0 by simp [logTurn]]
  abel

end LeanK6.Divisibility.FramingMotion
