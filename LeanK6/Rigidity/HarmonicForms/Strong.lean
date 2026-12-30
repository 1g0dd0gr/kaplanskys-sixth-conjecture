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

public import LeanK6.Rigidity.HarmonicForms.Quotient
public import LeanK6.Rigidity.HarmonicForms.Cross
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

set_option autoImplicit false

/-! §4.1. A strong maximum principle on a ball with explicit constants, and
the operator applied to the logarithm of the values of a metric. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

theorem Twice.exp {f : ℝ → ℝ} {b c : ℝ} (hf : Twice f b c) :
    Twice (fun t => Real.exp (f t)) (Real.exp (f 0)*b) (Real.exp (f 0)*(b^2+c)) := by
  have e := hf.comp (φ := Real.exp) (φ' := Real.exp) (φ₂ := Real.exp (f 0))
    (Eventually.of_forall fun y => Real.hasDerivAt_exp y) (Real.hasDerivAt_exp _)
  rwa [← mul_add] at e

section Ball
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem Frame.squares {κ : Type} [Fintype κ] {q : W →L[ℝ] W} {ξ : κ → W} (h : Frame q ξ) (z : W) :
    ∑ k, ⟪z,ξ k⟫^2 = ⟪q z,z⟫ := by
  rw [← h z,sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left,real_inner_comm (ξ k) z]; ring

variable (W) in
/-- The strong maximum principle. A subsolution on a ball which is smaller
than its bound at the centre is smaller than its bound inside. -/
theorem exists_strong {C η r : ℝ} (C0 : 0 ≤ C) (η0 : 0 < η) (r0 : 0 < r) (r1 : r ≤ 1/2) :
    ∃ β θ δ, 0 < β ∧ 0 < θ ∧ 0 < δ ∧ ∀ (a : W → W →L[ℝ] W) (y : W) (f : W → ℝ) (U : Set W)
      (m : ℝ), IsOpen U → closedBall y 1 ⊆ U → ContDiffOn ℝ ∞ f U →
        (∀ x ∈ closedBall y 1, (∀ v w, ⟪a x v,w⟫ = ⟪v,a x w⟫) ∧ (∀ v, 3/4*‖v‖^2 ≤ ⟪a x v,v⟫) ∧
          ∀ v, ⟪a x v,v⟫ ≤ 5/4*‖v‖^2) →
        (∀ x ∈ closedBall y 1, f x ≤ m) → (∀ x ∈ closedBall y r, f x ≤ f y+C*‖x-y‖) →
        f y ≤ m-η → (∀ x ∈ closedBall y 1, ∀ (ξ : Fin (finrank ℝ W) → W), Frame (a x) ξ →
          -δ ≤ ∑ k, hess f x (ξ k) (ξ k)) →
        ∀ x ∈ closedBall y 1, f x ≤ m-θ*(Real.exp (-β*‖x-y‖^2)-Real.exp (-β)) := by
  set n : ℝ := (finrank ℝ W : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set r₁ := min r (η/(2*(C+1))) with hr₁
  have r₁0 : 0 < r₁ := lt_min r0 (by positivity)
  have r₁1 : r₁ ≤ r := min_le_left _ _
  have Cr : C*r₁ ≤ η/2 := by
    calc C*r₁ ≤ C*(η/(2*(C+1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) C0
      _ = η/2*(C/(C+1)) := by field_simp
      _ ≤ η/2*1 := by
          have : C/(C+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          gcongr
      _ = _ := mul_one _
  set β := (5/2*n+1)/(3*r₁^2) with hβ
  have β0 : 0 < β := by positivity
  have βr : 3*β*r₁^2 = 5/2*n+1 := by rw [hβ]; field_simp
  set θ := η/2 with hθ
  have θ0 : 0 < θ := by positivity
  set δ := θ*β*Real.exp (-β)/2 with hδ
  have δ0 : 0 < δ := by positivity
  refine ⟨β,θ,δ,β0,θ0,δ0,fun a y f U m oU sU sm ell bd lip cen sub x hx => ?_⟩
  set ψ : W → ℝ := fun x => Real.exp (-β*‖x-y‖^2)-Real.exp (-β) with hψ
  have cψ : Continuous ψ := by fun_prop
  obtain ⟨z,hz,mz⟩ := (isCompact_closedBall y 1).exists_isMaxOn
    ⟨y,mem_closedBall_self zero_le_one⟩
      ((sm.continuousOn.mono sU).add (cψ.continuousOn.const_smul θ))
  have mz' : ∀ x ∈ closedBall y 1, f x+θ*ψ x ≤ f z+θ*ψ z := fun x hx => mz hx
  suffices g : f z+θ*ψ z ≤ m by
    have := mz' x hx
    linarith
  have ψ1 : ψ z ≤ 1 := by
    have h₁ : Real.exp (-β*‖z-y‖^2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ β*‖z-y‖^2 := by positivity
      linarith)
    have := Real.exp_pos (-β)
    simp only [hψ]; linarith
  have zy := mem_closedBall_iff_norm.mp hz
  -- near the centre
  rcases le_or_gt ‖z-y‖ r₁ with near | far
  · have h₁ := lip z (mem_closedBall_iff_norm.mpr (near.trans r₁1))
    have h₂ : C*‖z-y‖ ≤ C*r₁ := mul_le_mul_of_nonneg_left near C0
    have h₃ : θ*ψ z ≤ θ*1 := mul_le_mul_of_nonneg_left ψ1 θ0.le
    linarith
  -- on the boundary
  rcases eq_or_lt_of_le zy with bdry | inside
  · have : ψ z = 0 := by simp only [hψ]; rw [bdry]; simp
    rw [this,mul_zero,add_zero]; exact bd z hz
  -- a maximum inside contradicts the second order condition
  exfalso
  obtain ⟨sy,lo,up⟩ := ell z hz
  obtain ⟨ξ,hξ⟩ := exists_frame sy fun v => le_trans (by positivity) (lo v)
  have each : ∀ k, hess f z (ξ k) (ξ k)+
      θ*(Real.exp (-β*‖z-y‖^2)*((-β*(2*⟪z-y,ξ k⟫))^2+-β*(2*‖ξ k‖^2))) ≤ 0 := fun k => by
    have T₁ := twice_line (smooth_at oU sm (sU hz) 2) (ξ k)
    have T₂ := ((twice_sq (z-y) (ξ k)).const_smul (-β)).exp
    have T := T₁.add ((T₂.sub (Twice.const (Real.exp (-β)))).const_smul θ)
    simp only [smul_eq_mul,zero_smul,add_zero,sub_zero] at T
    refine (twice_max T ?_).2
    have cl : Tendsto (fun t : ℝ => z+t • ξ k) (𝓝 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => z+t • ξ k := by fun_prop
      simpa using this.tendsto 0
    have mem : closedBall y 1 ∈ 𝓝 z := by
      refine Filter.mem_of_superset (isOpen_ball.mem_nhds (x := z) (s := ball y 1)
        (mem_ball_iff_norm.mpr inside)) ball_subset_closedBall
    filter_upwards [cl.eventually mem] with t ht
    have := mz' (z+t • ξ k) ht
    have e : ∀ t : ℝ, z-y+t • ξ k = z+t • ξ k-y := fun t => by abel
    simp only [e,zero_smul,add_zero]
    exact this
  have sum := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => each k
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at sum
  have e : ∑ k, ((-β*(2*⟪z-y,ξ k⟫))^2+-β*(2*‖ξ k‖^2)) =
      4*β^2*⟪a z (z-y),z-y⟫-2*β*∑ k, ‖ξ k‖^2 := by
    rw [← hξ.squares,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e] at sum
  have low := sub z hz ξ hξ
  have ns := hξ.norm_sum up
  have q : r₁^2 ≤ ‖z-y‖^2 := pow_le_pow_left₀ r₁0.le far.le 2
  have key : β ≤ 4*β^2*⟪a z (z-y),z-y⟫-2*β*∑ k, ‖ξ k‖^2 := by
    have h₁ : 4*β^2*(3/4*r₁^2) ≤ 4*β^2*⟪a z (z-y),z-y⟫ :=
      mul_le_mul_of_nonneg_left (le_trans (by linarith) (lo (z-y))) (by positivity)
    have h₂ : 2*β*∑ k, ‖ξ k‖^2 ≤ 2*β*(n*(5/4)) := mul_le_mul_of_nonneg_left ns (by positivity)
    have h₃ : 4*β^2*(3/4*r₁^2) = β*(5/2*n+1) := by rw [← βr]; ring
    linarith
  have ex : Real.exp (-β) ≤ Real.exp (-β*‖z-y‖^2) := Real.exp_le_exp.mpr (by
    have : β*‖z-y‖^2 ≤ β*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) zy) β0.le
    linarith)
  have fin : 2*δ ≤ θ*(Real.exp (-β*‖z-y‖^2)*(4*β^2*⟪a z (z-y),z-y⟫-2*β*∑ k, ‖ξ k‖^2)) := by
    calc 2*δ = θ*(Real.exp (-β)*β) := by rw [hδ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul ex key β0.le (Real.exp_pos _).le) θ0.le
  linarith
end Ball

section Log
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {h : W → Form J} {U : Set W}

open Form

theorem log_smooth (sm : ContDiffOn ℝ ∞ h U) (pos : ∀ x ∈ U, h x ∈ Pos J) {v : E} (v0 : v ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => Real.log ⟪op (h x) v,v⟫) U := by
  let ℓ : Form J →L[ℝ] ℝ := ((innerSL ℝ).flip v).comp ((ContinuousLinearMap.apply ℝ E v).comp op)
  exact ContDiffOn.log (ℓ.contDiff.comp_contDiffOn sm) fun x hx => (pos x hx v v0).ne'

/-- The logarithm of the values of a metric with bounded tension is a
subsolution up to a constant. -/
theorem log_low (oU : IsOpen U) (sm : ContDiffOn ℝ ∞ h U) (pos : ∀ x ∈ U, h x ∈ Pos J) {x : W}
    (hx : x ∈ U) {q : W →L[ℝ] W} {F : ℝ} (ten : Tame h x q F) {κ : Type} [Fintype κ] {ξ : κ → W}
    (hξ : Frame q ξ) {v : E} (v0 : v ≠ 0) :
    -F ≤ ∑ k, hess (fun x => Real.log ⟪op (h x) v,v⟫) x (ξ k) (ξ k) := by
  have p := pos x hx v v0
  have each : ∀ k, (⟪op (hess h x (ξ k) (ξ k)) v,v⟫-⟪op (inv (h x)) (op (fderiv ℝ h x (ξ k)) v),
      op (fderiv ℝ h x (ξ k)) v⟫)/⟪op (h x) v,v⟫ ≤
        hess (fun x => Real.log ⟪op (h x) v,v⟫) x (ξ k) (ξ k) := fun k => by
    have T₁ := twice_line (smooth_at oU (log_smooth sm pos v0) hx 2) (ξ k)
    have T₂ := (((twice_line (smooth_at oU sm hx 2) (ξ k)).map (((innerSL ℝ).flip v).comp
      ((ContinuousLinearMap.apply ℝ E v).comp op) : Form J →L[ℝ] ℝ))).log (by
        simp only [zero_smul,add_zero]; exact p.ne')
    have e := (T₁.unique T₂).2
    rw [e]
    simp only [zero_smul,add_zero]
    change _ ≤ ⟪op (hess h x (ξ k) (ξ k)) v,v⟫/⟪op (h x) v,v⟫-
      (⟪op (fderiv ℝ h x (ξ k)) v,v⟫/⟪op (h x) v,v⟫)^2
    set a := op (inv (h x)) (op (fderiv ℝ h x (ξ k)) v) with ha
    have Pa : op (fderiv ℝ h x (ξ k)) v = op (h x) a := (Pos.right (pos x hx) _).symm
    have cs := cauchy (pos x hx) a v
    have k₁ : (⟪op (h x) a,v⟫/⟪op (h x) v,v⟫)^2 ≤ ⟪op (h x) a,a⟫/⟪op (h x) v,v⟫ := by
      rw [div_pow,div_le_div_iff₀ (by positivity) p]
      calc _ ≤ ⟪op (h x) a,a⟫*⟪op (h x) v,v⟫*⟪op (h x) v,v⟫ :=
            mul_le_mul_of_nonneg_right cs p.le
        _ = _ := by ring
    rw [Pa,real_inner_comm (op (h x) a) a,sub_div]
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => each k)
  rw [← Finset.sum_div,le_div_iff₀ p]
  have := (abs_le.mp (ten κ ξ hξ v)).1
  linarith
end Log

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
