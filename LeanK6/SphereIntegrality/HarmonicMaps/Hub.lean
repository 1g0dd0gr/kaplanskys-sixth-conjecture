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

public import LeanK6.SphereIntegrality.HarmonicMaps.Middle
public import LeanK6.SphereIntegrality.HarmonicMaps.Bend

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The identities at a centre

The equation of the sheets removes the third derivatives from the Laplacian of the
cutoff energy (`enr_lap`) and from the divergence of the current (`cur_div`). For the
resulting estimates and the small-cutoff identity for the divergence, see `hub` in
`LeanK6/SphereIntegrality/HarmonicMaps/Squares.lean`.
-/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : ℕ}

section Third
variable {Q : E → ℝ} {b : E → E →L[ℝ] E} {y : E}

/-- The third derivative. -/
def third (Q : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (hess Q) y

theorem hess_smooth (s : ContDiffAt ℝ ∞ Q y) : ContDiffAt ℝ ∞ (hess Q) y := (s.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
theorem third_has (s : ContDiffAt ℝ ∞ Q y) : HasFDerivAt (hess Q) (third Q y) y := ((hess_smooth s).differentiableAt (by simp)).hasFDerivAt

theorem third_swap (s : ContDiffAt ℝ ∞ Q y) (u v w : E) : third Q y u v w = third Q y v u w :=
  DFunLike.congr_fun (hess_symm (u := fderiv ℝ Q) ((s.fderiv_right (m := ∞) (by simp)).of_le two_inf) u v) w

theorem third_symm (s : ContDiffAt ℝ ∞ Q y) (u v w : E) : third Q y u v w = third Q y u w v := by
  have d : ∀ v w, HasFDerivAt (fun x => hess Q x v w) (((third Q y).flip v).flip w) y := fun v w =>
    (((third_has s).clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)).congr_fderiv (by ext u; simp)
  have e : (fun x => hess Q x v w) =ᶠ[𝓝 y] fun x => hess Q x w v :=
    ((s.of_le two_inf).eventually two_finite).mono fun x hx => hess_symm hx v w
  exact DFunLike.congr_fun ((d v w).unique ((d w v).congr_of_eventuallyEq e)) u

/-- The derivative of the equation. -/
theorem third_trace (s : ContDiffAt ℝ ∞ Q y) (sb : ContDiffAt ℝ ∞ b y) (b1 : b y = 1) (db : fderiv ℝ b y = 0)
    (h : ∀ᶠ z in 𝓝 y, lapl b Q z = 0) (v : E) : ∑ k, third Q y v (bas E k) (bas E k) = 0 := by
  have db' : HasFDerivAt b (0 : E →L[ℝ] E →L[ℝ] E) y := db ▸ (sb.differentiableAt (by simp)).hasFDerivAt
  have d : ∀ k, HasFDerivAt (fun x => hess Q x (b x (bas E k)) (bas E k)) (((third Q y).flip (bas E k)).flip (bas E k)) y := fun k =>
    (((third_has s).clm_apply (db'.clm_apply (hasFDerivAt_const (bas E k) y))).clm_apply (hasFDerivAt_const (bas E k) y)).congr_fderiv (by
      ext u; rw [b1]; simp)
  have t : HasFDerivAt (fun x => lapl b Q x) (∑ k, ((third Q y).flip (bas E k)).flip (bas E k)) y := by
    have := HasFDerivAt.fun_sum (u := univ) fun k _ => d k
    exact this
  have := DFunLike.congr_fun (t.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h)) v
  simpa [_root_.sum_apply] using this

theorem levi_deriv (s : ContDiffAt ℝ ∞ Q y) (u v w : E) :
    fderiv ℝ (levi Q) y u v w = third Q y u v w+third Q y u (Complex.I•v) (Complex.I•w) := by
  have d : HasFDerivAt (fun x => levi Q x v w) (((third Q y).flip v).flip w+((third Q y).flip (Complex.I•v)).flip (Complex.I•w)) y :=
    ((((third_has s).clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)).add
      (((third_has s).clm_apply (hasFDerivAt_const (Complex.I•v) y)).clm_apply (hasFDerivAt_const (Complex.I•w) y))).congr_fderiv (by ext u; simp)
  have d' := (((levi_smooth s).differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
  have := DFunLike.congr_fun (d'.unique d) u
  simpa using this

theorem levi_div (s : ContDiffAt ℝ ∞ Q y) (sb : ContDiffAt ℝ ∞ b y) (b1 : b y = 1) (db : fderiv ℝ b y = 0)
    (h : ∀ᶠ z in 𝓝 y, lapl b Q z = 0) : ∑ k, fderiv ℝ (levi Q) y (bas E k) (bas E k) = 0 := by
  ext w
  rw [_root_.sum_apply]
  simp_rw [levi_deriv s,sum_add_distrib]
  have a : ∑ k, third Q y (bas E k) (bas E k) w = 0 := by
    rw [← third_trace s sb b1 db h w]
    exact sum_congr rfl fun k _ => by rw [third_symm s,third_swap s]
  have c : ∑ k, third Q y (bas E k) (Complex.I•bas E k) (Complex.I•w) = 0 := by
    rw [← skew_trace (third_symm s (Complex.I•w))]
    exact sum_congr rfl fun k _ => by rw [third_symm s,third_swap s]
  rw [a,c]; simp
end Third

variable {D : Sheets E} {f : Fin N → Fin D.k} {δ : ℝ} {b : E → E →L[ℝ] E} {y : E}

/-- The derivatives of the gradients of the weights, and the lists of the part of type (1,1). -/
def Sheets.dlow (D : Sheets E) (f : Fin N → Fin D.k) (y v : E) : Fin N → E := fderiv ℝ (D.low f) y v
def Sheets.tl (D : Sheets E) (f : Fin N → Fin D.k) (y v : E) : Fin N → E := fun i => sharp E (D.two y (f i) v)

theorem low_list (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) : ContDiffAt ℝ ∞ (D.low f) y := contDiffAt_pi.mpr fun i => low_smooth s i

theorem dlow_eq (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (v : E) (i : Fin N) :
    D.dlow f y v i = sharp E ((D.m (f i) : ℝ)⁻¹•hess (D.Q (f i)) y v) := by
  rw [Sheets.dlow,first_proj (low_list s)]
  have h := (hess_deriv ((s (f i)).of_le two_inf)).const_smul (D.m (f i) : ℝ)⁻¹
  exact DFunLike.congr_fun ((sharp E).hasFDerivAt.comp y h).fderiv v

theorem low_second (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (v w : E) (i : Fin N) :
    hess (D.low f) y v w i = sharp E ((D.m (f i) : ℝ)⁻¹•third (D.Q (f i)) y v w) := by
  rw [second_proj (low_list s)]
  let P : (E →L[ℝ] ℝ) →L[ℝ] E := (D.m (f i) : ℝ)⁻¹•sharp E
  have e : (fun x => D.low f x i) = P ∘ fderiv ℝ (D.Q (f i)) := funext fun x => map_smul (sharp E) _ _
  have := hess_comp (v := P) (φ := fderiv ℝ (D.Q (f i))) (z := y) P.contDiff.contDiffAt (((s (f i)).fderiv_right (m := ∞) (by simp)).of_le two_inf) v w
  have z : hess P (fderiv ℝ (D.Q (f i)) y) = 0 := by
    rw [hess,funext fun x => P.fderiv (x := x)]; exact (hasFDerivAt_const _ _).fderiv
  rw [z,P.fderiv] at this
  rw [e]
  refine this.trans ((zero_add _).trans ?_)
  exact (map_smul (sharp E) _ _).symm

section Centre
variable (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (sb : ContDiffAt ℝ ∞ b y) (b1 : b y = 1) (db : fderiv ℝ b y = 0)
  (h : ∀ l, ∀ᶠ z in 𝓝 y, lapl b (D.Q l) z = 0)
include s sb b1 db h

theorem enr_lap (hδ : δ ≠ 0) : ∑ k, hess (fun x => D.enr f δ (b x) x) y (bas E k) (bas E k) =
    ∑ k, hess ridge (δ⁻¹•D.low f y) (D.dlow f y (bas E k)) (D.dlow f y (bas E k))+
      fderiv ℝ gr (gram (δ⁻¹•D.low f y) (δ⁻¹•D.low f y)) (gram (fun i => (∑ k, hess b y (bas E k) (bas E k)) (D.low f y i)) (D.low f y)) := by
  have e : ∀ k, hess (fun x => D.enr f δ (b x) x) y (bas E k) (bas E k) = _ := fun k => cut_second sb (low_list (f := f) s) b1 db hδ (bas E k)
  simp_rw [e,sum_add_distrib]
  have z : ∑ k, hess (D.low f) y (bas E k) (bas E k) = 0 := by
    funext i
    rw [Finset.sum_apply]
    simp_rw [low_second s]
    rw [← map_sum,← smul_sum,Pi.zero_apply]
    have : ∑ k, third (D.Q (f i)) y (bas E k) (bas E k) = 0 := by
      ext w
      rw [_root_.sum_apply,zero_apply,← third_trace (s (f i)) sb b1 db (h (f i)) w]
      exact sum_congr rfl fun k _ => by rw [third_symm (s _),third_swap (s _)]
    rw [this,smul_zero,map_zero]
  have z₁ : ∑ k, fderiv ℝ gr (gram (δ⁻¹•D.low f y) (δ⁻¹•D.low f y)) (gramL (Fin N) E (hess (D.low f) y (bas E k) (bas E k)) (D.low f y)+
      gramL (Fin N) E (D.low f y) (hess (D.low f) y (bas E k) (bas E k))) = 0 := by
    rw [← map_sum,sum_add_distrib,← map_sum,← _root_.sum_apply,← map_sum,z]; simp
  rw [z₁,add_zero,← map_sum]
  congr 2
  funext i j
  simp only [Finset.sum_apply,_root_.sum_apply]
  exact (sum_inner _ _ _).symm

theorem cur_div (hδ : δ ≠ 0) : ∑ k, fderiv ℝ (fun x => D.cur f δ (b x) x) y (bas E k) (bas E k) =
    1/2*∑ k, hess ridge (δ⁻¹•D.low f y) (D.dlow f y (bas E k)) (D.tl f y (bas E k)) := by
  have st : ∀ v, ContDiffAt ℝ ∞ (fun x => D.tl f x v) y := fun v => contDiffAt_pi.mpr fun i =>
    (sharp E).contDiff.contDiffAt.comp y (((levi_smooth (s (f i))).const_smul (D.m (f i) : ℝ)⁻¹).clm_apply contDiffAt_const)
  have e₁ : ∀ k, fderiv ℝ (fun x => D.cur f δ (b x) x) y (bas E k) (bas E k) = fderiv ℝ (fun x => fderiv ℝ gr
      ((δ^2)⁻¹•gram (fun i => b x (D.low f x i)) (D.low f x)) (gram (D.tl f x (bas E k)) (fun j => b x (D.low f x j)))) y (bas E k) := fun k => by
    have d := ((cur_smooth (f := f) (δ := δ) s sb).differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (bas E k) y)
    have g : (fun x => D.cur f δ (b x) x (bas E k)) = fun x => fderiv ℝ gr ((δ^2)⁻¹•gram (fun i => b x (D.low f x i)) (D.low f x))
        (gram (D.tl f x (bas E k)) (fun j => b x (D.low f x j))) := funext fun x => by
      change fderiv ℝ gr _ (D.arg f (b x) x (bas E k)) = _
      rw [D.arg_gram]; rfl
    have := DFunLike.congr_fun d.fderiv (bas E k)
    rw [g] at this
    exact Eq.trans (by simp) this.symm
  have e := fun k => (e₁ k).trans (cut_flux sb (low_list (f := f) s) (st (bas E k)) b1 db hδ (bas E k))
  simp_rw [e,sum_add_distrib]
  have z : ∑ k, fderiv ℝ (fun x => D.tl f x (bas E k)) y (bas E k) = 0 := by
    funext i
    rw [Finset.sum_apply]
    have a : ∀ k, fderiv ℝ (fun x => D.tl f x (bas E k)) y (bas E k) i =
        sharp E ((D.m (f i) : ℝ)⁻¹•fderiv ℝ (levi (D.Q (f i))) y (bas E k) (bas E k)) := fun k => by
      rw [first_proj (st _)]
      have d := (sharp E).hasFDerivAt.comp y (((((levi_smooth (s (f i))).differentiableAt (by simp)).hasFDerivAt).const_smul (D.m (f i) : ℝ)⁻¹).clm_apply
        (hasFDerivAt_const (bas E k) y))
      refine (DFunLike.congr_fun d.fderiv (bas E k)).trans ?_
      simp
    simp_rw [a]
    rw [← map_sum,← smul_sum,levi_div (s _) sb b1 db (h _),smul_zero,map_zero]; rfl
  have z₁ : ∑ k, fderiv ℝ gr (gram (δ⁻¹•D.low f y) (δ⁻¹•D.low f y))
      (gramL (Fin N) E (fderiv ℝ (fun x => D.tl f x (bas E k)) y (bas E k)) (D.low f y)) = 0 := by
    rw [← map_sum,← _root_.sum_apply,← map_sum,z]; simp
  rw [mul_sum]
  refine Eq.trans ?_ (add_zero _)
  rw [← z₁]; rfl
end Centre
end HarmonicMaps
