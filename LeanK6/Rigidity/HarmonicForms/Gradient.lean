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

public import LeanK6.Rigidity.HarmonicForms.Doubling
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

set_option autoImplicit false

/-! §4.1. The second order operators without first order terms and the
gradient estimate for their solutions. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric
open scoped RealInnerProductSpace ContDiff

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The trace of a bilinear map against an operator. -/
def tr₂ (q : W →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] V) : V :=
  ∑ i, B (q (stdOrthonormalBasis ℝ W i)) (stdOrthonormalBasis ℝ W i)

/-- The second order operator with coefficients `a`. -/
def lapl (a : W → W →L[ℝ] W) (u : W → V) (x : W) : V := tr₂ (a x) (hess u x)

theorem Frame.lapl {κ : Type*} [Fintype κ] {a : W → W →L[ℝ] W} {x : W} {ξ : κ → W}
    (h : Frame (a x) ξ) (u : W → V) : ∑ k, hess u x (ξ k) (ξ k) = lapl a u x :=
  h.trace (stdOrthonormalBasis ℝ W) (hess u x)

theorem tr₂_map (T : V →L[ℝ] V') (q : W →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] V) :
    T (tr₂ q B) = ∑ i, T (B (q (stdOrthonormalBasis ℝ W i)) (stdOrthonormalBasis ℝ W i)) :=
  map_sum T _ _

/-- The gradient estimate on a ball. -/
theorem gradient {a : W → W →L[ℝ] W} {c : W} {r Λ M F : ℝ} (h : Calm a c r Λ) (hr : 0 < r)
    {u : W → V} (smooth : ∀ x ∈ ball c r, ContDiffAt ℝ 2 u x)
    (cont : ContinuousOn u (closedBall c r)) (bound : ∀ x ∈ closedBall c r, ‖u x‖ ≤ M)
    (hF : ∀ x ∈ ball c r, ‖lapl a u x‖ ≤ F) :
    ‖fderiv ℝ u c‖ ≤ 4*r*F+(80*finrank ℝ W+8)*M/r := by
  have cc : c ∈ ball c r := mem_ball_self hr
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bound c (ball_subset_closedBall cc))
  have F0 : 0 ≤ F := (norm_nonneg _).trans (hF c cc)
  set K := 4*r*F+(80*finrank ℝ W+8)*M/r with hK
  have K0 : 0 ≤ K := by positivity
  -- the estimate for a functional
  have main : ∀ ℓ : V →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → ∀ x ∈ closedBall c r, ℓ (u x)-ℓ (u c) ≤ K*‖x-c‖ := by
    intro ℓ hℓ
    have le : ∀ v, |ℓ v| ≤ ‖v‖ := fun v =>
      (ℓ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hℓ)
    have sub : Coupled a (fun x y => ℓ (u x)-ℓ (u y)) c r (2*F) := by
      intro x hx y hy _ κ _ ξ η fξ fη Φ b s e₀ touch tw
      have each : ∀ k, ℓ (hess u x (ξ k) (ξ k))-ℓ (hess u y (η k) (η k)) ≤ s k := by
        intro k
        have t := ((twice_line (smooth x hx) (ξ k)).map ℓ).sub
          ((twice_line (smooth y hy) (η k)).map ℓ)
        refine (t.le_of_touch (tw k) (by simp [e₀]) ?_).2
        have c₁ : ContinuousAt (fun t : ℝ => (x+t • ξ k,y+t • η k)) 0 := by fun_prop
        have c₂ : (fun t : ℝ => (x+t • ξ k,y+t • η k)) 0 = (x,y) := by simp
        exact c₁.eventually (by rw [c₂]; exact touch)
      have e₁ := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => each k
      rw [Finset.sum_sub_distrib,← map_sum,← map_sum,fξ.lapl,fη.lapl] at e₁
      have h₁ := (abs_le.mp ((le _).trans (hF x hx))).1
      have h₂ := (abs_le.mp ((le _).trans (hF y hy))).2
      linarith
    have d := doubling h hr (M := 2*M) (F := 2*F) (by positivity) (by positivity)
      (L := fun x y => ℓ (u x)-ℓ (u y)) (by
        have c₁ : ContinuousOn (fun x => ℓ (u x)) (closedBall c r) :=
          ℓ.continuous.comp_continuousOn cont
        have c₂ : ContinuousOn (fun p : W × W => ℓ (u p.1)) (closedBall c r ×ˢ closedBall c r) :=
          c₁.comp continuousOn_fst fun p hp => hp.1
        have c₃ : ContinuousOn (fun p : W × W => ℓ (u p.2)) (closedBall c r ×ˢ closedBall c r) :=
          c₁.comp continuousOn_snd fun p hp => hp.2
        exact c₂.sub c₃) (fun x _ => (sub_self _).le)
      (fun x hx y hy => by
        have h₁ := (abs_le.mp ((le _).trans (bound x hx))).2
        have h₂ := (abs_le.mp ((le _).trans (bound y hy))).1
        linarith) sub
    intro x hx
    refine (d x hx).trans (le_of_eq ?_)
    rw [hK]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ K0 fun v => ?_
  obtain ⟨ℓ,hℓ,eℓ⟩ := exists_dual_vector'' ℝ (fderiv ℝ u c v)
  have t := ((twice_line (smooth c cc) v).map ℓ).first
  rw [show ℓ (fderiv ℝ u c v) = ‖fderiv ℝ u c v‖ by simpa using eℓ] at t
  have s := hasDerivAt_iff_tendsto_slope.mp t
  have s' := s.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from
    fun t ht => ne_of_gt ht))
  refine le_of_tendsto s' ?_
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, c+t • v ∈ closedBall c r := by
    have c₁ : ContinuousAt (fun t : ℝ => c+t • v) 0 := by fun_prop
    refine nhdsWithin_le_nhds (c₁.eventually ?_)
    have : (fun t : ℝ => c+t • v) 0 = c := by simp
    rw [this]; exact closedBall_mem_nhds c hr
  filter_upwards [near,self_mem_nhdsWithin] with t ht (pt : 0 < t)
  rw [slope_def_field,sub_zero,div_le_iff₀ pt]
  have := main ℓ hℓ _ ht
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pt] at this
  simp only [zero_smul,add_zero]
  linarith

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
