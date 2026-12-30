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

public import LeanK6.SphereIntegrality.HarmonicMaps.Flow
public import LeanK6.Rigidity.HarmonicForms.Natural

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The cutoff function of matrices and lists, and traces

`ridge_gram` compares the second derivatives of the cutoff function on lists
and on matrices. The other lemmas are product rules and traces. -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

theorem two_inf : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

section Bilin
variable {W F G H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem first_bilin (B : F →L[ℝ] G →L[ℝ] H) {f : W → F} {g : W → G} {x : W} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : W) :
    fderiv ℝ (fun y => B (f y) (g y)) x v = B (fderiv ℝ f x v) (g x)+B (f x) (fderiv ℝ g x v) := by
  refine (DFunLike.congr_fun ((B.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv v).trans ?_
  simp [add_comm]

/-- The second derivative of a product. -/
theorem second_bilin (B : F →L[ℝ] G →L[ℝ] H) {f : W → F} {g : W → G} {x : W} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (v w : W) :
    hess (fun y => B (f y) (g y)) x v w = B (hess f x v w) (g x)+B (fderiv ℝ f x w) (fderiv ℝ g x v)+
      (B (fderiv ℝ f x v) (fderiv ℝ g x w)+B (f x) (hess g x v w)) := by
  have dh : DifferentiableAt ℝ (fderiv ℝ fun y => B (f y) (g y)) x :=
    (((B.contDiff.contDiffAt.comp x hf).clm_apply hg).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have sf : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have sg : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  have a : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : W → W →L[ℝ] V}, DifferentiableAt ℝ T x →
      fderiv ℝ (fun y => T y w) x v = fderiv ℝ T x v w := fun h => by
    rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]; simp
  rw [hess,← a dh]
  have e : (fun y => fderiv ℝ (fun y => B (f y) (g y)) y w) =ᶠ[𝓝 x] fun y => B (fderiv ℝ f y w) (g y)+B (f y) (fderiv ℝ g y w) := by
    filter_upwards [(hf.of_le two_inf).eventually two_finite,(hg.of_le two_inf).eventually two_finite] with y h₁ h₂
    exact first_bilin B (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)) w
  have d₁ : DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x := (sf.clm_apply contDiffAt_const).differentiableAt (by simp)
  have d₂ : DifferentiableAt ℝ (fun y => fderiv ℝ g y w) x := (sg.clm_apply contDiffAt_const).differentiableAt (by simp)
  have df := hf.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  rw [e.fderiv_eq]
  refine (DFunLike.congr_fun (fderiv_fun_add ((B.differentiableAt.comp x d₁).clm_apply dg) ((B.differentiableAt.comp x df).clm_apply d₂)) v).trans ?_
  change fderiv ℝ (fun y => B (fderiv ℝ f y w) (g y)) x v+fderiv ℝ (fun y => B (f y) (fderiv ℝ g y w)) x v = _
  rw [first_bilin B d₁ dg,first_bilin B df d₂,a (sf.differentiableAt (by simp)),a (sg.differentiableAt (by simp))]; rfl
end Bilin

section Gram
variable {η : Type} [Fintype η] [DecidableEq η] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The matrix of the inner products as a bilinear map. -/
def gramL (η V : Type) [Fintype η] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (η → V) →L[ℝ] (η → V) →L[ℝ] (η → η → ℝ) := LinearMap.toContinuousLinearMap
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ (gram : (η → V) → (η → V) → η → η → ℝ)
    (fun a a' c => by funext i j; exact inner_add_left _ _ _) (fun s a c => by funext i j; exact real_inner_smul_left _ _ _)
    (fun a c c' => by funext i j; exact inner_add_right _ _ _) (fun s a c => by funext i j; exact real_inner_smul_right _ _ _))
theorem gramL_apply (a c : η → V) : gramL η V a c = gram a c := rfl

theorem part_flip (f : η → η) (G : η → η → ℝ) : Coincide.part f (fun i j => G j i) = Coincide.part f G := by
  rw [part_apply,part_apply]
  simp_rw [mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : f j = f i
  · rw [ite_eq_left h.symm,ite_eq_left h,h]
  · rw [ite_eq_right (Ne.symm h),ite_eq_right h]
theorem gr_flip (G : η → η → ℝ) : gr (fun i j => G j i) = gr G := by
  rw [gr,gr]; congr 2; funext f; rw [valg,valg,part_flip]

/-- The transposition of matrices. -/
def flipL (η : Type) [Fintype η] : (η → η → ℝ) →L[ℝ] (η → η → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun G i j => G j i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem gr_flip_deriv {G : η → η → ℝ} (h : flipL η G = G) (M : η → η → ℝ) : fderiv ℝ gr G (flipL η M) = fderiv ℝ gr G M := by
  have e : (gr : (η → η → ℝ) → ℝ) ∘ flipL η = gr := funext gr_flip
  have := fderiv_comp G (gr_smooth.differentiable (by simp) (flipL η G)) (flipL η).differentiableAt
  rw [e,(flipL η).fderiv,h] at this
  exact (DFunLike.congr_fun this M).symm

theorem gr_flip_second {G S : η → η → ℝ} (h : flipL η G = G) (hS : flipL η S = S) (M : η → η → ℝ) :
    hess gr G S (flipL η M) = hess gr G S M := by
  have e : (gr : (η → η → ℝ) → ℝ) ∘ flipL η = gr := funext gr_flip
  have := hess_comp (v := (gr : (η → η → ℝ) → ℝ)) (φ := flipL η) (z := G) (gr_smooth.contDiffAt.of_le two_inf) ((flipL η).contDiff.contDiffAt) S M
  have z : hess (flipL η) G = 0 := by
    rw [hess,funext fun x => (flipL η).fderiv (x := x)]; exact (hasFDerivAt_const _ _).fderiv
  rw [e,(flipL η).fderiv,h,hS,z] at this
  simpa using this.symm

/-- The second derivatives of the cutoff function on lists and on matrices. -/
theorem ridge_gram (c a h : η → V) : hess ridge c a h =
    2*(hess gr (gram c c) (gram a c+gram c a) (gram h c)+fderiv ℝ gr (gram c c) (gram a h)) := by
  have e : (ridge : (η → V) → ℝ) = gr ∘ fun c => gramL η V c c := funext fun c => (gr_gram c).symm
  have s : ContDiffAt ℝ ∞ (fun c => gramL η V c c) c := ((gramL η V).contDiff.clm_apply contDiff_id).contDiffAt
  have f₁ : ∀ v, fderiv ℝ (fun c => gramL η V c c) c v = gram v c+gram c v := fun v => by
    have := first_bilin (gramL η V) (f := id) (g := id) (x := c) differentiableAt_id differentiableAt_id v
    rw [fderiv_id] at this; exact this
  have f₂ : hess (fun c => gramL η V c c) c a h = gram h a+gram a h := by
    have := second_bilin (gramL η V) (f := id) (g := id) (x := c) contDiffAt_id contDiffAt_id a h
    have z : hess (id : (η → V) → η → V) c = 0 := by
      have : fderiv ℝ (id : (η → V) → η → V) = fun _ => ContinuousLinearMap.id ℝ _ := funext fun x => fderiv_id
      rw [hess,this]; exact (hasFDerivAt_const _ _).fderiv
    rw [fderiv_id,z] at this
    refine this.trans ?_
    change gramL η V 0 c+gram h a+(gram a h+gramL η V c 0) = _
    rw [map_zero,map_zero]; simp
  have fl : ∀ a c : η → V, flipL η (gram a c) = gram c a := fun a c => by funext i j; exact real_inner_comm _ _
  rw [e,hess_comp (gr_smooth.contDiffAt.of_le two_inf) (s.of_le two_inf),f₁,f₁,f₂]
  change hess gr (gram c c) (gram a c+gram c a) (gram h c+gram c h)+fderiv ℝ gr (gram c c) (gram h a+gram a h) = _
  have p₁ := gr_flip_second (fl c c) (S := gram a c+gram c a) (by rw [map_add,fl,fl,add_comm]) (gram h c)
  have p₂ := gr_flip_deriv (fl c c) (gram a h)
  rw [fl] at p₁ p₂
  rw [map_add (hess gr (gram c c) (gram a c+gram c a)),map_add (fderiv ℝ gr (gram c c)),p₁,p₂]
  ring
end Gram

section Trace
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem turn_trace (B : E →L[ℝ] E →L[ℝ] V) : ∑ k, B (Complex.I•bas E k) (Complex.I•bas E k) = ∑ k, B (bas E k) (bas E k) := by
  have f := ClosedHermitianForm.frame_one (W := E)
  rw [f.trace (bas E) B]
  exact f.turn.trace (bas E) B

theorem skew_trace {B : E →L[ℝ] E →L[ℝ] V} (h : ∀ v w, B v w = B w v) : ∑ k, B (bas E k) (Complex.I•bas E k) = 0 := by
  have t := turn_trace (B.bilinearComp (ContinuousLinearMap.id ℝ E) (rotL E))
  have e : ∀ v, (B.bilinearComp (ContinuousLinearMap.id ℝ E) (rotL E)) v v = B v (Complex.I•v) := fun v => rfl
  simp_rw [e] at t
  have n : ∀ v : E, B (Complex.I•v) (Complex.I•Complex.I•v) = -B v (Complex.I•v) := fun v => by
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,h]
  simp_rw [n] at t
  rw [sum_neg_distrib] at t
  have : (2 : ℝ)•∑ k, B (bas E k) (Complex.I•bas E k) = 0 := by
    rw [two_smul]; nth_rw 1 [← t]; exact neg_add_cancel _
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero
end Trace
end HarmonicMaps
