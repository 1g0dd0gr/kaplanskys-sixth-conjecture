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

public import LeanK6.SphereIntegrality.HarmonicMaps.Polar

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The derivatives of the cutoff energy and current at a centre

At a point where the metric is one to first order the second derivative of the
cutoff energy and the derivative of the cutoff current are given by the second
derivative of the cutoff function on lists. -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {η : Type} [Fintype η] [DecidableEq η]

theorem first_proj {f : W → η → V} {x : W} (h : ContDiffAt ℝ ∞ f x) (v : W) (i : η) : fderiv ℝ f x v i = fderiv ℝ (fun y => f y i) x v := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : η => V) i).hasFDerivAt.comp x (h.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact (DFunLike.congr_fun this v).symm

theorem second_proj {f : W → η → V} {x : W} (h : ContDiffAt ℝ ∞ f x) (v w : W) (i : η) : hess f x v w i = hess (fun y => f y i) x v w := by
  let P : (η → V) →L[ℝ] V := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : η => V) i
  have := hess_comp (v := P) (φ := f) (z := x) P.contDiff.contDiffAt (h.of_le two_inf) v w
  have z : hess P (f x) = 0 := by
    rw [hess,funext fun x => P.fderiv (x := x)]; exact (hasFDerivAt_const _ _).fderiv
  rw [z,P.fderiv] at this
  exact ((this.trans (zero_add _)).symm)

variable {b : W → V →L[ℝ] V} {c t : W → η → V} {y : W}

theorem apply_smooth (sb : ContDiffAt ℝ ∞ b y) (sc : ContDiffAt ℝ ∞ c y) : ContDiffAt ℝ ∞ (fun x i => b x (c x i)) y :=
  contDiffAt_pi.mpr fun i => sb.clm_apply (contDiffAt_pi.mp sc i)

theorem apply_first (sb : ContDiffAt ℝ ∞ b y) (sc : ContDiffAt ℝ ∞ c y) (b1 : b y = 1) (db : fderiv ℝ b y = 0) (v : W) :
    fderiv ℝ (fun x i => b x (c x i)) y v = fderiv ℝ c y v := by
  funext i
  have := first_bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (sb.differentiableAt (by simp)) ((contDiffAt_pi.mp sc i).differentiableAt (by simp)) v
  rw [first_proj (apply_smooth sb sc),first_proj sc]
  refine this.trans ?_
  rw [db,b1]; simp

theorem apply_second (sb : ContDiffAt ℝ ∞ b y) (sc : ContDiffAt ℝ ∞ c y) (b1 : b y = 1) (db : fderiv ℝ b y = 0) (v w : W) :
    hess (fun x i => b x (c x i)) y v w = (fun i => hess b y v w (c y i))+hess c y v w := by
  funext i
  have := second_bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) sb (contDiffAt_pi.mp sc i) v w
  rw [second_proj (apply_smooth sb sc),Pi.add_apply,second_proj sc]
  refine this.trans ?_
  rw [db,b1]; simp

theorem hess_const_mul {f : W → ℝ} (h : ContDiffAt ℝ ∞ f y) (r : ℝ) (v w : W) : hess (fun x => r*f x) y v w = r*hess f y v w := by
  have := hess_comp (v := ContinuousLinearMap.lsmul ℝ ℝ r) (φ := f) (z := y) (ContinuousLinearMap.contDiff _).contDiffAt (h.of_le two_inf) v w
  have z : hess (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) r) (f y) = 0 := by
    rw [hess,funext fun x => (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) r).fderiv (x := x)]; exact (hasFDerivAt_const _ _).fderiv
  rw [z,ContinuousLinearMap.fderiv] at this
  exact this.trans (zero_add _)

theorem gram_smul (r s : ℝ) (a c : η → V) : gram (r•a) (s•c) = (r*s)•gram a c := by
  funext i j; change ⟪r•a i,s•c j⟫ = r*s*⟪a i,c j⟫
  rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

variable {δ : ℝ}

/-- The second derivative of the cutoff energy. -/
theorem cut_second (sb : ContDiffAt ℝ ∞ b y) (sc : ContDiffAt ℝ ∞ c y) (b1 : b y = 1) (db : fderiv ℝ b y = 0) (hδ : δ ≠ 0) (v : W) :
    hess (fun x => δ^2*gr ((δ^2)⁻¹•gram (fun i => b x (c x i)) (c x))) y v v =
      hess ridge (δ⁻¹•c y) (fderiv ℝ c y v) (fderiv ℝ c y v)+
        fderiv ℝ gr (gram (δ⁻¹•c y) (δ⁻¹•c y)) (gram (fun i => hess b y v v (c y i)) (c y))+
          fderiv ℝ gr (gram (δ⁻¹•c y) (δ⁻¹•c y)) (gramL η V (hess c y v v) (c y)+gramL η V (c y) (hess c y v v)) := by
  set G := gram (δ⁻¹•c y) (δ⁻¹•c y) with hG
  set h := fderiv ℝ c y v with hh
  let B : (η → V) →L[ℝ] (η → V) →L[ℝ] (η → η → ℝ) := (δ^2)⁻¹•gramL η V
  have Ba : ∀ a c, B a c = (δ^2)⁻¹•gram a c := fun a c => rfl
  have su := apply_smooth sb sc
  have sB : ContDiffAt ℝ ∞ (fun x => B (fun i => b x (c x i)) (c x)) y := (B.contDiff.contDiffAt.comp y su).clm_apply sc
  have u1 : (fun i => b y (c y i)) = c y := by rw [b1]; rfl
  have GB : B (c y) (c y) = G := by rw [Ba,hG,gram_smul]; congr 1; field_simp
  have f₁ := first_bilin B (su.differentiableAt (by simp)) (sc.differentiableAt (by simp)) v
  have f₂ := second_bilin B su sc v v
  rw [apply_first sb sc b1 db,u1] at f₁ f₂
  rw [apply_second sb sc b1 db] at f₂
  have e : (fun x => gr ((δ^2)⁻¹•gram (fun i => b x (c x i)) (c x))) = gr ∘ fun x => B (fun i => b x (c x i)) (c x) := rfl
  have fl : ∀ a c : η → V, flipL η (gram a c) = gram c a := fun a c => by funext i j; exact real_inner_comm _ _
  rw [hess_const_mul (by rw [e]; exact gr_smooth.contDiffAt.comp y sB),e,
    hess_comp (gr_smooth.contDiffAt.of_le two_inf) (sB.of_le two_inf),f₁,f₂,u1,GB,ridge_gram,← hG]
  simp only [Ba,← gramL_apply]
  have p₁ := gr_flip_second (fl (δ⁻¹•c y) (δ⁻¹•c y)) (S := gram h (c y)+gram (c y) h) (by rw [map_add,fl,fl,add_comm]) (gram h (c y))
  rw [fl,← hG] at p₁
  have r₁ : gram h (δ⁻¹•c y) = δ⁻¹•gram h (c y) := by simpa using gram_smul 1 δ⁻¹ h (c y)
  have r₂ : gram (δ⁻¹•c y) h = δ⁻¹•gram (c y) h := by simpa using gram_smul δ⁻¹ 1 (c y) h
  simp only [gramL_apply] at *
  rw [r₁,r₂]
  have a₁ : gram ((fun i => hess b y v v (c y i))+hess c y v v) (c y) = gram (fun i => hess b y v v (c y i)) (c y)+gram (hess c y v v) (c y) := by
    funext i j; exact inner_add_left _ _ _
  rw [a₁]
  simp only [← smul_add,map_smul,smul_apply,smul_eq_mul]
  rw [map_add (hess gr G (gram h (c y)+gram (c y) h)),p₁]
  simp only [map_add]
  field_simp
  ring

/-- The derivative of the cutoff current. -/
theorem cut_flux (sb : ContDiffAt ℝ ∞ b y) (sc : ContDiffAt ℝ ∞ c y) (st : ContDiffAt ℝ ∞ t y) (b1 : b y = 1) (db : fderiv ℝ b y = 0) (hδ : δ ≠ 0) (v : W) :
    fderiv ℝ (fun x => fderiv ℝ gr ((δ^2)⁻¹•gram (fun i => b x (c x i)) (c x)) (gram (t x) (fun j => b x (c x j)))) y v =
      1/2*hess ridge (δ⁻¹•c y) (fderiv ℝ c y v) (t y)+
        fderiv ℝ gr (gram (δ⁻¹•c y) (δ⁻¹•c y)) (gramL η V (fderiv ℝ t y v) (c y)) := by
  set G := gram (δ⁻¹•c y) (δ⁻¹•c y) with hG
  set h := fderiv ℝ c y v with hh
  let B : (η → V) →L[ℝ] (η → V) →L[ℝ] (η → η → ℝ) := (δ^2)⁻¹•gramL η V
  have Ba : ∀ a c, B a c = (δ^2)⁻¹•gram a c := fun a c => rfl
  have su := apply_smooth sb sc
  have sB : ContDiffAt ℝ ∞ (fun x => B (fun i => b x (c x i)) (c x)) y := (B.contDiff.contDiffAt.comp y su).clm_apply sc
  have sA : ContDiffAt ℝ ∞ (fun x => gramL η V (t x) (fun i => b x (c x i))) y := ((gramL η V).contDiff.contDiffAt.comp y st).clm_apply su
  have u1 : (fun i => b y (c y i)) = c y := by rw [b1]; rfl
  have GB : B (c y) (c y) = G := by rw [Ba,hG,gram_smul]; congr 1; field_simp
  have f₁ := first_bilin B (su.differentiableAt (by simp)) (sc.differentiableAt (by simp)) v
  have f₂ := first_bilin (gramL η V) (st.differentiableAt (by simp)) (su.differentiableAt (by simp)) v
  rw [apply_first sb sc b1 db,u1] at f₁ f₂
  have dg : HasFDerivAt (fderiv ℝ gr) (hess gr G) (B (fun i => b y (c y i)) (c y)) := by
    rw [u1,GB]; exact hess_deriv (gr_smooth.contDiffAt.of_le two_inf)
  have d := ((dg.comp y (sB.differentiableAt (by simp)).hasFDerivAt).clm_apply (sA.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine (DFunLike.congr_fun d v).trans ?_
  change fderiv ℝ gr (B (fun i => b y (c y i)) (c y)) (fderiv ℝ (fun x => gramL η V (t x) (fun i => b x (c x i))) y v)+
    hess gr G (fderiv ℝ (fun x => B (fun i => b x (c x i)) (c x)) y v) (gramL η V (t y) (fun i => b y (c y i))) = _
  rw [f₁,f₂,u1,GB,ridge_gram,← hG]
  have fl : ∀ a c : η → V, flipL η (gram a c) = gram c a := fun a c => by funext i j; exact real_inner_comm _ _
  have p := gr_flip_deriv (fl (δ⁻¹•c y) (δ⁻¹•c y)) (gram (t y) h)
  rw [fl,← hG] at p
  have r₁ : gram h (δ⁻¹•c y) = δ⁻¹•gram h (c y) := by simpa using gram_smul 1 δ⁻¹ h (c y)
  have r₂ : gram (δ⁻¹•c y) h = δ⁻¹•gram (c y) h := by simpa using gram_smul δ⁻¹ 1 (c y) h
  have r₃ : gram (t y) (δ⁻¹•c y) = δ⁻¹•gram (t y) (c y) := by simpa using gram_smul 1 δ⁻¹ (t y) (c y)
  simp only [Ba,gramL_apply]
  rw [r₁,r₂,r₃,p]
  simp only [← smul_add,map_smul,smul_apply,smul_eq_mul,map_add]
  field_simp
  ring
end HarmonicMaps
