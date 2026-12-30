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

public import LeanK6.Rigidity.HarmonicForms.Jets

@[expose] public section

set_option autoImplicit false

/-! §4.1. One-forms with values in a representation, read in the normal
charts. The part of type (1,1) of the derivative is compatible with the
holomorphic changes of charts. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Transform
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Twice the part of type (1,1) of the derivative of a one-form. -/
def lev (F : W → W →L[ℝ] V) (x v w : W) : V :=
  fderiv ℝ F x v w+fderiv ℝ F x (turn W w) (turn W v)

theorem fderiv_turn {φ : W → W'} {y : W} (h : ContDiffAt ℂ ∞ φ y) (v : W) :
    fderiv ℝ φ y (turn W v) = turn W' (fderiv ℝ φ y v) := by
  rw [(fderiv_holo (h.of_le (by norm_num))).self_of_nhds]
  exact map_smul (fderiv ℂ φ y) Complex.I v

variable {F : W' → W' →L[ℝ] V} {F' : W → W →L[ℝ] V'} {κ : V →L[ℝ] V'} {φ : W → W'} {y : W}

/-- The derivative of a one-form under a change of coordinates. -/
theorem deriv_change (hφ : ContDiffAt ℂ ∞ φ y) (hF : DifferentiableAt ℝ F (φ y))
    (e : ∀ᶠ z in 𝓝 y, ∀ w, F' z w = κ (F (φ z) (fderiv ℝ φ z w))) (v w : W) :
    fderiv ℝ F' y v w = κ (fderiv ℝ F (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)+
      F (φ y) (hess φ y v w)) := by
  have rφ : ContDiffAt ℝ 2 φ y := (hφ.restrict_scalars ℝ).of_le (by norm_num)
  have e' : F' =ᶠ[𝓝 y] fun z => κ.comp ((F (φ z)).comp (fderiv ℝ φ z)) := by
    filter_upwards [e] with z hz using ContinuousLinearMap.ext hz
  have d₁ : HasFDerivAt (fun z => F (φ z)) ((fderiv ℝ F (φ y)).comp (fderiv ℝ φ y)) y :=
    hF.hasFDerivAt.comp y (rφ.differentiableAt (by simp)).hasFDerivAt
  have d₂ := (hasFDerivAt_const κ y).clm_comp (d₁.clm_comp (hess_deriv rφ))
  rw [e'.fderiv_eq,d₂.fderiv]
  change κ (F (φ y) (hess φ y v w)+fderiv ℝ F (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w))+
    (0 : V →L[ℝ] V') (F (φ y) (fderiv ℝ φ y w)) = _
  rw [zero_apply,add_zero,add_comm]

/-- The part of type (1,1) under a holomorphic change of coordinates. -/
theorem lev_change (hφ : ContDiffAt ℂ ∞ φ y) (hF : DifferentiableAt ℝ F (φ y))
    (e : ∀ᶠ z in 𝓝 y, ∀ w, F' z w = κ (F (φ z) (fderiv ℝ φ z w))) (v w : W) :
    lev F' y v w = κ (lev F (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)) := by
  have rφ : ContDiffAt ℝ 2 φ y := (hφ.restrict_scalars ℝ).of_le (by norm_num)
  have h := hess_turn (hφ.of_le (by norm_num)) w v
  rw [lev,lev,deriv_change hφ hF e,deriv_change hφ hF e,fderiv_turn hφ,fderiv_turn hφ,
    turn_apply w,turn_apply v,h,hess_symm rφ v w,← map_add,map_neg]
  congr 1
  rw [turn_apply,turn_apply]
  abel

/-- The trace of a bilinear map against an operator with a frame. -/
theorem Frame.sum {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {κ : Type*} [Fintype κ]
    {q : W →L[ℝ] W} {ξ : κ → W} (h : Frame q ξ) (b : W →ₗ[ℝ] W →ₗ[ℝ] Z) :
    ∑ k, b (ξ k) (ξ k) = ∑ k, b (q (bas W k)) (bas W k) := by
  have e : ∀ i, b (q (bas W i)) (bas W i) = ∑ k, ⟪ξ k,bas W i⟫ • b (ξ k) (bas W i) := fun i => by
    rw [← h (bas W i),map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,LinearMap.smul_apply]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← (bas W).sum_repr' (ξ k)]
  conv_lhs => enter [1]; rw [(bas W).sum_repr' (ξ k)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,real_inner_comm]

/-- The trace against the metric under a holomorphic change of coordinates. -/
theorem trace_law {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {a : W →L[ℂ] W} {a' : W' →L[ℂ] W'}
    (symm : ∀ v w, inner ℂ (a v) w = inner ℂ v (a w)) (pos : ∀ v, 0 ≤ (inner ℂ (a v) v).re)
    (hφ : ContDiffAt ℂ ∞ φ y)
    (e : a' = (fderiv ℂ φ y).comp (a.comp (ContinuousLinearMap.adjoint (fderiv ℂ φ y))))
    {b : W →ₗ[ℝ] W →ₗ[ℝ] Z} {b' : W' →ₗ[ℝ] W' →ₗ[ℝ] Z}
    (hb : ∀ v w, b v w = b' (fderiv ℝ φ y v) (fderiv ℝ φ y w)) :
    ∑ k, b (re a (bas W k)) (bas W k) = ∑ k, b' (re a' (bas W' k)) (bas W' k) := by
  obtain ⟨ξ,hξ⟩ := exists_frame (q := re a) (fun v w => congrArg Complex.re (symm v w)) pos
  have p := hξ.push (fderiv ℂ φ y)
  rw [← e] at p
  have d : fderiv ℝ φ y = (fderiv ℂ φ y).restrictScalars ℝ :=
    (fderiv_holo (hφ.of_le (by norm_num))).self_of_nhds
  rw [← hξ.sum,← p.sum]
  simp_rw [hb,d]
  rfl
end Transform

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem semidef (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    0 ≤ (Inner.inner ℂ (K.a p x v) v).re := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [inner_zero_right]; exact le_rfl
  · exact (K.posdef p x hx v hv).le

/-- A one-form with values in a representation. -/
structure Field (σ : Γ → V →L[ℝ] V) where
  val : X → K.E → K.E →L[ℝ] V
  smooth : ∀ p, ContDiffOn ℝ ∞ (val p) (ball 0 (K.r p))
  law : ∀ p q (g : Γ), ∀ y ∈ ball (0 : K.E) (K.r q), ∀ φ : K.E → K.E,
    (∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) → φ y ∈ ball (0 : K.E) (K.r p) → (∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) →
      ∀ w, val q y w = σ g (val p (φ y) (fderiv ℝ φ y w))

variable {K} {σ : Γ → V →L[ℝ] V} (F : K.Field σ)

/-- The law in a neighbourhood. -/
theorem Field.near {p q : X} {g : Γ} {y : K.E} (hy : y ∈ ball (0 : K.E) (K.r q)) {φ : K.E → K.E}
    (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : K.E) (K.r p))
    (e : ∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) :
    ∀ᶠ z in 𝓝 y, ∀ w, F.val q z w = σ g (F.val p (φ z) (fderiv ℝ φ z w)) := by
  filter_upwards [isOpen_ball.mem_nhds hy,
    hφ.self_of_nhds.continuousAt.eventually (isOpen_ball.mem_nhds hp),
    e.eventually_nhds,hφ.eventually_nhds] with z h₁ h₂ h₃ h₄
  exact F.law p q g z h₁ φ h₄ h₂ h₃

theorem Field.diff (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    DifferentiableAt ℝ (F.val p) x :=
  ((F.smooth p).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

/-- The part of type (1,1) of the derivative in two charts. -/
theorem Field.lev_law {p q : X} {g : Γ} {y : K.E} (hy : y ∈ ball (0 : K.E) (K.r q))
    {φ : K.E → K.E} (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : K.E) (K.r p))
    (e : ∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) (v w : K.E) :
    lev (F.val q) y v w = σ g (lev (F.val p) (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)) :=
  lev_change hφ.self_of_nhds (F.diff p hp) (F.near hy hφ hp e) v w

/-- The divergence at the centre of a chart. -/
def Field.flat (p : X) : V := ∑ k, fderiv ℝ (F.val p) 0 (bas K.E k) (bas K.E k)

/-- `lev` as a bilinear map. -/
def levL {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (F : W → W →L[ℝ] V) (x : W) : W →ₗ[ℝ] W →ₗ[ℝ] V :=
  lin₂ (fderiv ℝ F x)+((lin₂ (fderiv ℝ F x)).compl₁₂ (turn W) (turn W)).flip

theorem levL_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (F : W → W →L[ℝ] V) (x v w : W) : levL F x v w = lev F x v w := rfl

/-- The trace of the part of type (1,1). -/
theorem lev_trace {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (F : W → W →L[ℝ] V) (x : W) {κ : Type*} [Fintype κ] {b : W →L[ℂ] W}
    {ξ : κ → W} (f : Frame (re b) ξ) :
    ∑ k, lev F x (ξ k) (ξ k) = (2 : ℝ) • ∑ k, fderiv ℝ F x (re b (bas W k)) (bas W k) := by
  have h₁ := f.sum (lin₂ (fderiv ℝ F x))
  have h₂ := f.turn.sum (lin₂ (fderiv ℝ F x))
  rw [two_smul]
  nth_rewrite 1 [show ∑ k, fderiv ℝ F x (re b (bas W k)) (bas W k) =
    ∑ k, lin₂ (fderiv ℝ F x) (re b (bas W k)) (bas W k) from rfl]
  rw [show ∑ k, fderiv ℝ F x (re b (bas W k)) (bas W k) =
    ∑ k, lin₂ (fderiv ℝ F x) (re b (bas W k)) (bas W k) from rfl]
  nth_rewrite 1 [← h₁]
  rw [← h₂,← Finset.sum_add_distrib]
  rfl

theorem frame_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] : Frame (re (1 : W →L[ℂ] W)) (fun k => bas W k) := frame_basis (bas W)

/-- The divergence at a point of a chart. -/
theorem Field.trace_at (h1 : ∀ v, σ 1 v = v) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) :
    ∑ k, fderiv ℝ (F.val p) x (re (K.a p x) (bas K.E k)) (bas K.E k) = F.flat (K.c p x) := by
  have h0 : (0 : K.E) ∈ ball 0 (K.r (K.c p x)) := mem_ball_self (K.pos _)
  obtain ⟨φ,N,oN,yN,-,φy,sφ,mφ,eq,law⟩ := K.change p (K.c p x) 1 x hx 0 h0 (by
    rw [K.centre,one_smul])
  have hφ : ContDiffAt ℂ ∞ φ 0 := sφ.contDiffAt (oN.mem_nhds yN)
  have l := law 0 yN
  rw [φy,K.one] at l
  have pu := (frame_one (W := K.E)).push (fderiv ℂ φ 0)
  rw [← l] at pu
  have t₁ := lev_trace (F.val p) x pu
  have t₂ := lev_trace (F.val (K.c p x)) 0 (frame_one (W := K.E))
  have d : fderiv ℝ φ 0 = (fderiv ℂ φ 0).restrictScalars ℝ :=
    (fderiv_holo (hφ.of_le (by norm_num))).self_of_nhds
  have e : ∀ k, lev (F.val (K.c p x)) 0 (bas K.E k) (bas K.E k) =
      lev (F.val p) x (fderiv ℂ φ 0 (bas K.E k)) (fderiv ℂ φ 0 (bas K.E k)) := fun k => by
    have := F.lev_law (p := p) (g := 1) h0
      (by filter_upwards [oN.mem_nhds yN] with z hz using sφ.contDiffAt (oN.mem_nhds hz)) (by rw [φy]; exact hx)
      (by filter_upwards [oN.mem_nhds yN] with z hz using eq z hz) (bas K.E k) (bas K.E k)
    rw [h1,φy,d] at this
    exact this
  simp_rw [e] at t₂
  have := t₁.symm.trans t₂
  exact smul_right_injective V (two_ne_zero (α := ℝ)) this

/-- The derivative of the harmonic equation at the centre of a chart. -/
theorem Field.flat_deriv (h1 : ∀ v, σ 1 v = v) (h : ∀ p, F.flat p = 0) (p : X) (m : K.E) :
    ∑ k, hess (F.val p) 0 m (bas K.E k) (bas K.E k) = 0 := by
  have h0 : (0 : K.E) ∈ ball 0 (K.r p) := mem_ball_self (K.pos p)
  have dF : HasFDerivAt (fderiv ℝ (F.val p)) (hess (F.val p) 0) 0 :=
    hess_deriv (at_two isOpen_ball (F.smooth p) h0)
  have da : HasFDerivAt (fun x => re (K.a p x)) (0 : K.E →L[ℝ] K.E →L[ℝ] K.E) 0 := by
    have d := (((K.smooth p).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt
      (by simp)).hasFDerivAt
    rw [K.flat] at d
    exact ((ContinuousLinearMap.restrictScalarsL ℂ K.E K.E ℝ ℝ).hasFDerivAt.comp 0 d).congr_fderiv
      (ContinuousLinearMap.comp_zero _)
  have each : ∀ k, HasFDerivAt (fun x => fderiv ℝ (F.val p) x (re (K.a p x) (bas K.E k)) (bas K.E k))
      ((ContinuousLinearMap.apply ℝ V (bas K.E k)).comp
        ((ContinuousLinearMap.apply ℝ (K.E →L[ℝ] V) (bas K.E k)).comp (hess (F.val p) 0))) 0 := by
    intro k
    have d₁ : HasFDerivAt (fun x => re (K.a p x) (bas K.E k)) (0 : K.E →L[ℝ] K.E) 0 :=
      ((ContinuousLinearMap.apply ℝ K.E (bas K.E k)).hasFDerivAt.comp 0 da).congr_fderiv
        (ContinuousLinearMap.comp_zero _)
    have d₂ := (dF.clm_apply d₁).clm_apply (hasFDerivAt_const (bas K.E k) 0)
    refine d₂.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [K.one]
  have s := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => each k
  have e : (fun x => ∑ k, fderiv ℝ (F.val p) x (re (K.a p x) (bas K.E k)) (bas K.E k))
      =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    rw [F.trace_at h1 p hx,h]
  have u := congrArg (fun T : K.E →L[ℝ] V => T m)
    (s.unique ((hasFDerivAt_const (0 : V) (0 : K.E)).congr_of_eventuallyEq e))
  simpa using u

/-- A real one-form from its smooth local expressions and their transformation law. -/
def OneForm.of (f : X → K.E → K.E →ₗ[ℝ] ℝ)
    (smooth : ∀ p v, ContDiffOn ℝ ∞ (fun x => f p x v) (ball 0 (K.r p)))
    (law : ∀ p q (g : Γ), ∀ y ∈ ball (0 : K.E) (K.r q), ∀ φ : K.E → K.E,
      (∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) → φ y ∈ ball (0 : K.E) (K.r p) → (∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) →
        ∀ w, f q y w = f p (φ y) (fderiv ℝ φ y w)) : K.OneForm where
  val p x := LinearMap.toContinuousLinearMap (f p x)
  smooth p := contDiffOn_clm_apply.mpr fun v => smooth p v
  law p q g y hy φ hφ hp e := ContinuousLinearMap.ext fun w => law p q g y hy φ hφ hp e w

theorem OneForm.of_div {f : X → K.E → K.E →ₗ[ℝ] ℝ}
    {smooth : ∀ p v, ContDiffOn ℝ ∞ (fun x => f p x v) (ball 0 (K.r p))}
    {law : ∀ p q (g : Γ), ∀ y ∈ ball (0 : K.E) (K.r q), ∀ φ : K.E → K.E,
      (∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) → φ y ∈ ball (0 : K.E) (K.r p) → (∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) →
        ∀ w, f q y w = f p (φ y) (fderiv ℝ φ y w)} {p : X} {d : Fin (finrank ℝ K.E) → K.E →L[ℝ] ℝ}
    (h : ∀ k, HasFDerivAt (fun x => f p x (bas K.E k)) (d k) 0) :
    (OneForm.of f smooth law).div p = ∑ k, d k (bas K.E k) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : (0 : K.E) ∈ ball 0 (K.r p) := mem_ball_self (K.pos p)
  have D : HasFDerivAt ((OneForm.of f smooth law).val p)
      (fderiv ℝ ((OneForm.of f smooth law).val p) 0) 0 :=
    (((OneForm.of f smooth law).smooth p).contDiffAt (isOpen_ball.mem_nhds h0)
      |>.differentiableAt (by simp)).hasFDerivAt
  have D' : HasFDerivAt (fun x => f p x (bas K.E k)) _ 0 :=
    (ContinuousLinearMap.apply ℝ ℝ (bas K.E k)).hasFDerivAt.comp (0 : K.E) D
  have u := congrArg (fun T : K.E →L[ℝ] ℝ => T (bas K.E k)) (D'.unique (h k))
  exact u
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
