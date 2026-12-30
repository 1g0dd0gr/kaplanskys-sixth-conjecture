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

public import LeanK6.SphereIntegrality.HarmonicMaps.Squares

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The Laplacian of the metric at the centres is bounded

The charts at the points of `X` are not uniform, but the Laplacian of the
inverse metric at the centre is determined by the metric in finitely many
charts (`curv_local`), hence bounded on `X` (`exists_curv`). -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The adjoint of an operator applied to a vector, linear in the operator. -/
def adj (u : E) : (E →L[ℝ] E) →L[ℝ] E := (sharp E).comp (ContinuousLinearMap.compL ℝ E E ℝ (innerSL ℝ u))
theorem adj_inner (u : E) (T : E →L[ℝ] E) (x : E) : ⟪adj u T,x⟫ = ⟪u,T x⟫ := sharp_inner _ _

theorem hess_clm {W F G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : F →L[ℝ] G) {f : W → F} {x : W} (h : ContDiffAt ℝ ∞ f x) (v w : W) : hess (fun y => P (f y)) x v w = P (hess f x v w) := by
  have := hess_comp (v := P) (φ := f) (z := x) P.contDiff.contDiffAt (h.of_le two_inf) v w
  have z : hess P (f x) = 0 := by
    rw [hess,funext fun x => P.fderiv (x := x)]; exact (hasFDerivAt_const _ _).fderiv
  rw [z,P.fderiv] at this
  exact this.trans (zero_add _)
theorem first_clm {W F G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : F →L[ℝ] G) {f : W → F} {x : W} (h : ContDiffAt ℝ ∞ f x) (v : W) : fderiv ℝ (fun y => P (f y)) x v = P (fderiv ℝ f x v) :=
  DFunLike.congr_fun (P.hasFDerivAt.comp x (h.differentiableAt (by simp)).hasFDerivAt).fderiv v

theorem curv_local {φ : E → E} {A b : E → E →L[ℝ] E} {y : E} (hφ : ContDiffAt ℂ ∞ φ y) (sA : ContDiffAt ℝ ∞ A (φ y)) (sb : ContDiffAt ℝ ∞ b y)
    (b1 : b y = 1) (db : fderiv ℝ b y = 0) (law : ∀ᶠ z in 𝓝 y, ∀ u w, ⟪A (φ z) u,w⟫ = ⟪b z (adj u (fderiv ℝ φ z)),adj w (fderiv ℝ φ z)⟫)
    (low : ∀ u, 3/4*‖u‖^2 ≤ ⟪A (φ y) u,u⟫) {M : ℝ} (M1 : 1 ≤ M) (m₀ : ‖A (φ y)‖ ≤ M) (m₁ : ‖fderiv ℝ A (φ y)‖ ≤ M) (m₂ : ‖hess A (φ y)‖ ≤ M) :
    ‖∑ k, hess b y (bas E k) (bas E k)‖ ≤ 4*(finrank ℝ E*(M^3+8*M^4)) := by
  have M0 : 0 ≤ M := by linarith
  have rφ : ContDiffAt ℝ ∞ φ y := hφ.restrict_scalars ℝ
  have sS : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := rφ.fderiv_right (by simp)
  set S := fderiv ℝ φ y with hS
  let p : E → E := fun u => adj u S
  let dp : E → E → E := fun u v => adj u (hess φ y v)
  have padd : ∀ (T : E →L[ℝ] E) u u', adj (u+u') T = adj u T+adj u' T := fun T u u' => ext_inner_right ℝ fun x => by
    rw [inner_add_left,adj_inner,adj_inner,adj_inner,inner_add_left]
  have psmul : ∀ (T : E →L[ℝ] E) (r : ℝ) u, adj (r•u) T = r•adj u T := fun T r u => ext_inner_right ℝ fun x => by
    rw [real_inner_smul_left,adj_inner,adj_inner,real_inner_smul_left]
  have sp : ∀ u, ContDiffAt ℝ ∞ (fun z => adj u (fderiv ℝ φ z)) y := fun u => (adj u).contDiff.contDiffAt.comp y sS
  -- the norms
  have l₀ : ∀ u w, ⟪A (φ y) u,w⟫ = ⟪p u,p w⟫ := fun u w => by rw [law.self_of_nhds,b1]; rfl
  have pl : ∀ u, ‖u‖ ≤ 2*‖p u‖ := fun u => by
    have := low u
    rw [l₀,real_inner_self_eq_norm_sq] at this
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [norm_nonneg u]
  have pu : ∀ u, ‖p u‖ ≤ M*‖u‖ := fun u => by
    have h : ‖p u‖^2 ≤ M*‖u‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← l₀,pow_two,← mul_assoc]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (((A (φ y)).le_opNorm u).trans (mul_le_mul_of_nonneg_right m₀ (norm_nonneg _))) (norm_nonneg _))
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have onto : ∀ x, ∃ u, p u = x := by
    let P : E →ₗ[ℝ] E := { toFun := p, map_add' := padd S, map_smul' := psmul S }
    have : Function.Injective P := (injective_iff_map_eq_zero P).mpr fun u h => by
      have := pl u
      change p u = 0 at h
      rw [h,norm_zero,mul_zero] at this
      exact norm_le_zero_iff.mp this
    exact LinearMap.surjective_of_injective this
  have hSn : ∀ v, ‖S v‖ ≤ M*‖v‖ := fun v => by
    have h : ‖S v‖^2 ≤ (M*‖v‖)*‖S v‖ := by
      rw [← real_inner_self_eq_norm_sq,← adj_inner]
      calc _ ≤ ‖p (S v)‖*‖v‖ := real_inner_le_norm _ _
        _ ≤ (M*‖S v‖)*‖v‖ := mul_le_mul_of_nonneg_right (pu _) (norm_nonneg _)
        _ = _ := by ring
    rcases eq_or_lt_of_le (norm_nonneg (S v)) with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by rw [← pow_two]; exact h) h0
  -- the first derivative of the law
  let T : E → E → (E →L[ℝ] E) →L[ℝ] ℝ := fun u w => (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E u)
  have Ta : ∀ u w R, T u w R = ⟪R u,w⟫ := fun u w R => by
    change ⟪w,R u⟫ = _; exact real_inner_comm _ _
  have sAφ : ContDiffAt ℝ ∞ (fun z => A (φ z)) y := sA.comp y rφ
  have ap : ∀ u, ContDiffAt ℝ ∞ (fun z => b z (adj u (fderiv ℝ φ z))) y := fun u => sb.clm_apply (sp u)
  have ap₁ : ∀ u v, fderiv ℝ (fun z => b z (adj u (fderiv ℝ φ z))) y v = dp u v := fun u v => by
    refine (first_bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (sb.differentiableAt (by simp)) ((sp u).differentiableAt (by simp)) v).trans ?_
    rw [db,b1,first_clm (adj u) sS]; simp [dp,hess]
  have law' : ∀ u w, (fun z => T u w (A (φ z))) =ᶠ[𝓝 y] fun z => innerSL ℝ (b z (adj u (fderiv ℝ φ z))) (adj w (fderiv ℝ φ z)) := fun u w =>
    law.mono fun z hz => (Ta _ _ _).trans (hz u w)
  have first : ∀ u w v, ⟪fderiv ℝ A (φ y) (S v) u,w⟫ = ⟪dp u v,p w⟫+⟪p u,dp w v⟫ := fun u w v => by
    have := DFunLike.congr_fun ((law' u w).fderiv_eq (𝕜 := ℝ)) v
    have r := first_bilin (innerSL ℝ (E := E)) ((ap u).differentiableAt (by simp)) ((sp w).differentiableAt (by simp)) v
    rw [ap₁,first_clm (adj w) sS,b1] at r
    have l := first_clm (T u w) sAφ v
    have c : fderiv ℝ (fun z => A (φ z)) y v = fderiv ℝ A (φ y) (S v) :=
      DFunLike.congr_fun (fderiv_comp y (sA.differentiableAt (by simp)) (rφ.differentiableAt (by simp))) v
    rw [c,Ta] at l
    exact l.symm.trans (this.trans r)
  have hi : ∀ v x, hess φ y v (Complex.I•x) = Complex.I•hess φ y v x := fun v x => by
    rw [hess_holo (hφ.of_le two_inf),hess_holo (hφ.of_le two_inf),map_smul]
  have hi' : ∀ v x, hess φ y (Complex.I•v) x = Complex.I•hess φ y v x := fun v x => by
    rw [hess_symm (rφ.of_le two_inf),hi,hess_symm (rφ.of_le two_inf)]
  have Si : ∀ v, S (Complex.I•v) = Complex.I•S v := fun v => by
    rw [hS,(fderiv_holo (hφ.of_le two_inf)).self_of_nhds]; exact map_smul (fderiv ℂ φ y) _ _
  have pi' : ∀ w, p (Complex.I•w) = Complex.I•p w := fun w => ext_inner_right ℝ fun x => by
    rw [adj_inner,turn_left,turn_left,adj_inner,Si]
  have dpi : ∀ w v, dp (Complex.I•w) (Complex.I•v) = dp w v := fun w v => ext_inner_right ℝ fun x => by
    rw [adj_inner,adj_inner,turn_left,hi',smul_smul,Complex.I_mul_I,neg_one_smul,inner_neg_right,neg_neg]
  have dpi' : ∀ w v, dp w (Complex.I•v) = -(Complex.I•dp w v) := fun w v => ext_inner_right ℝ fun x => by
    rw [adj_inner,inner_neg_left,turn_left,adj_inner,hi',hi,neg_neg]
  have half : ∀ u w v, 2*⟪dp u v,p w⟫ = ⟪fderiv ℝ A (φ y) (S v) u,w⟫-⟪fderiv ℝ A (φ y) (S (Complex.I•v)) u,Complex.I•w⟫ := fun u w v => by
    rw [first,first,dpi,dpi',pi',inner_neg_left]
    have := turn_inner (dp u v) (p w)
    rw [turn_apply,turn_apply] at this
    rw [this]; ring
  have dA : ∀ u w v, |⟪fderiv ℝ A (φ y) (S v) u,w⟫| ≤ M^2*‖v‖*‖u‖*‖w‖ := fun u w v => by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ M*(M*‖v‖) := mul_le_mul m₁ (hSn v) (norm_nonneg _) M0
      _ = _ := by ring
  have ni : ∀ v : E, ‖Complex.I•v‖ = ‖v‖ := fun v => by rw [norm_smul,Complex.norm_I,one_mul]
  have dpn : ∀ u v, ‖dp u v‖ ≤ 2*M^2*‖v‖*‖u‖ := fun u v => by
    obtain ⟨w,hw⟩ := onto (dp u v)
    have h := half u w v
    rw [hw,real_inner_self_eq_norm_sq] at h
    have a := (abs_le.mp (dA u w v)).2
    have b := (abs_le.mp (dA u (Complex.I•w) (Complex.I•v))).1
    rw [ni,ni] at b
    have c := pl w
    rw [hw] at c
    have d : M^2*‖v‖*‖u‖*‖w‖ ≤ M^2*‖v‖*‖u‖*(2*‖dp u v‖) := mul_le_mul_of_nonneg_left c (by positivity)
    rcases eq_or_lt_of_le (norm_nonneg (dp u v)) with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      nlinarith
  -- the second derivative of the law
  have Δp : ∀ u, ∑ k, adj u (hess (fderiv ℝ φ) y (bas E k) (bas E k)) = 0 := fun u => by
    rw [← map_sum]
    have : ∑ k, hess (fderiv ℝ φ) y (bas E k) (bas E k) = 0 := by
      ext x
      rw [_root_.sum_apply]
      have h : ContDiffAt ℂ ∞ (fun z => fderiv ℂ φ z x) y := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have t := trace_holo (h.of_le two_inf) (ClosedHermitianForm.frame_one (W := E))
      refine Eq.trans (sum_congr rfl fun k _ => ?_) t
      have e : (fun z => fderiv ℂ φ z x) =ᶠ[𝓝 y] fun z => fderiv ℝ φ z x := (fderiv_holo (hφ.of_le two_inf)).mono fun z hz => by
        beta_reduce; rw [hz]; rfl
      rw [hess_congr e]
      exact (hess_clm (ContinuousLinearMap.apply ℝ E x) sS _ _).symm
    rw [this,map_zero]
  have ap₂ : ∀ u v, hess (fun z => b z (adj u (fderiv ℝ φ z))) y v v = hess b y v v (p u)+adj u (hess (fderiv ℝ φ) y v v) := fun u v => by
    refine (second_bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) sb (sp u) v v).trans ?_
    rw [db,b1,hess_clm (adj u) sS]; simp [p,hS]
  have second : ∀ u w, ⟪(∑ k, hess b y (bas E k) (bas E k)) (p u),p w⟫ =
      ∑ k, (⟪hess A (φ y) (S (bas E k)) (S (bas E k)) u,w⟫-2*⟪dp u (bas E k),dp w (bas E k)⟫) := fun u w => by
    have r : ∀ v, ⟪hess A (φ y) (S v) (S v) u,w⟫+T u w (fderiv ℝ A (φ y) (hess φ y v v)) = ⟪hess b y v v (p u),p w⟫+⟪adj u (hess (fderiv ℝ φ) y v v),p w⟫+
        2*⟪dp u v,dp w v⟫+⟪p u,adj w (hess (fderiv ℝ φ) y v v)⟫ := fun v => by
      have := DFunLike.congr_fun (DFunLike.congr_fun (hess_congr (law' u w)) v) v
      have r := second_bilin (innerSL ℝ (E := E)) (ap u) (sp w) v v
      rw [ap₁,ap₂,first_clm (adj w) sS,hess_clm (adj w) sS,b1] at r
      have l := hess_clm (T u w) sAφ v v
      have c := hess_comp (sA.of_le two_inf) (rφ.of_le two_inf) v v
      change hess (fun z => A (φ z)) y v v = _ at c
      rw [c,map_add,Ta] at l
      refine l.symm.trans (this.trans (r.trans ?_))
      change ⟪hess b y v v (p u)+adj u (hess (fderiv ℝ φ) y v v),p w⟫+⟪dp u v,dp w v⟫+(⟪dp u v,dp w v⟫+⟪p u,_⟫) = _
      rw [inner_add_left]; ring
    have t : ∑ k, hess φ y (bas E k) (bas E k) = 0 := trace_holo (hφ.of_le two_inf) (ClosedHermitianForm.frame_one (W := E))
    have q := sum_congr (rfl : (univ : Finset (Fin (finrank ℝ E))) = univ) fun k _ => r (bas E k)
    simp only [sum_add_distrib] at q
    rw [← map_sum,← map_sum,t,map_zero,map_zero,← sum_inner,← inner_sum,← sum_inner,← sum_inner,Δp,Δp,inner_zero_left,inner_zero_right] at q
    rw [sum_sub_distrib,_root_.sum_apply,← sum_inner]
    linarith
  have M3 : 0 ≤ M^3+8*M^4 := by positivity
  have bound : ∀ u w, |⟪(∑ k, hess b y (bas E k) (bas E k)) (p u),p w⟫| ≤ finrank ℝ E*(M^3+8*M^4)*(‖u‖*‖w‖) := fun u w => by
    rw [second]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (M^3+8*M^4)*(‖u‖*‖w‖)) fun k _ => ?_).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring))
    have n1 : ‖bas E k‖ = 1 := (bas E).orthonormal.1 k
    have s1 : ‖S (bas E k)‖ ≤ M := by simpa [n1] using hSn (bas E k)
    have a : |⟪hess A (φ y) (S (bas E k)) (S (bas E k)) u,w⟫| ≤ M*M*M*‖u‖*‖w‖ := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ s1 (norm_nonneg _) (by positivity))
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul m₂ s1 (norm_nonneg _) M0)
    have b : |⟪dp u (bas E k),dp w (bas E k)⟫| ≤ (2*M^2*‖u‖)*(2*M^2*‖w‖) := by
      have h₁ := dpn u (bas E k); have h₂ := dpn w (bas E k)
      rw [n1,mul_one] at h₁ h₂
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨w,hw⟩ := onto ((∑ k, hess b y (bas E k) (bas E k)) (p u))
  set R := (∑ k, hess b y (bas E k) (bas E k)) (p u) with hR
  have h := (abs_le.mp (bound u w)).2
  rw [← hR,hw,real_inner_self_eq_norm_sq] at h
  have c := pl w
  rw [hw] at c
  have d := mul_le_mul (pl u) c (norm_nonneg _) (by positivity)
  have e := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ finrank ℝ E*(M^3+8*M^4))
  rcases eq_or_lt_of_le (norm_nonneg R) with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith

variable {Γ X : Type} [Group Γ] [MulAction Γ X]

/-- The Laplacian of the inverse metric at the centres is bounded. -/
theorem exists_curv (K : ClosedHermitianForm Γ X) : ∃ C : ℝ, ∀ p, ‖∑ k, hess (fun z => re (K.a p z)) 0 (bas K.E k) (bas K.E k)‖ ≤ C := by
  obtain ⟨s⟩ := K.exists_scale
  have each : ∀ i : s.net.ι, ∃ M, 1 ≤ M ∧ ∀ x ∈ closedBall (0 : K.E) (s.δ (s.centre i)), ‖re (K.a (s.centre i) x)‖ ≤ M ∧ ‖fderiv ℝ (fun z => re (K.a (s.centre i) z)) x‖ ≤ M ∧
      ‖hess (fun z => re (K.a (s.centre i) z)) x‖ ≤ M := fun i => by
    have sub : closedBall (0 : K.E) (s.δ (s.centre i)) ⊆ ball 0 (K.r (s.centre i)) := closedBall_subset_ball (by have := s.ten (s.centre i); have := s.pos (s.centre i); linarith)
    obtain ⟨M,M1,h⟩ := exists_below (isCompact_closedBall (0 : K.E) (s.δ (s.centre i))) isOpen_ball sub (K.re_smooth (s.centre i)) 2
    have h₁ := below_succ.mp h
    have h₂ := below_succ.mp h₁.2
    exact ⟨M,M1,fun x hx => ⟨h₁.1 x hx,h₂.1 x hx,h₂.2.point hx⟩⟩
  choose M M1 hM using each
  refine ⟨∑ i, 4*(finrank ℝ K.E*(M i^3+8*M i^4)),fun p => ?_⟩
  obtain ⟨g,i,x,hx,e⟩ := s.net.cover p
  have hx' : x ∈ ball (0 : K.E) 4 := ball_subset_ball (by norm_num) hx
  have h0 : (0 : K.E) ∈ ball 0 (K.r p) := mem_ball_self (K.pos p)
  have M0 : ∀ i, 0 ≤ M i := fun i => by linarith [M1 i]
  refine LE.le.trans ?_ (single_le_sum (f := fun i => 4*(finrank ℝ K.E*(M i^3+8*M i^4))) (fun i _ => by have := M0 i; positivity) (mem_univ i))
  obtain ⟨φ,U,oU,yU,sU,φy,sφ,mφ,eq,law⟩ := K.change (s.centre i) p g (s.δ (s.centre i)•x) (s.mem (by norm_num) hx') 0 h0 (by rw [K.centre]; exact e.symm)
  have mem : φ 0 ∈ closedBall (0 : K.E) (s.δ (s.centre i)) := by
    rw [φy,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (s.pos (s.centre i))]
    have := mem_ball_zero_iff.mp hx; have := s.pos (s.centre i); nlinarith
  have hφ : ContDiffAt ℂ ∞ φ 0 := sφ.contDiffAt (oU.mem_nhds yU)
  have m := hM i _ mem
  refine curv_local (A := fun z => re (K.a (s.centre i) z)) hφ ((K.re_smooth (s.centre i)).contDiffAt (isOpen_ball.mem_nhds (mφ yU))) ((K.re_smooth p).contDiffAt (isOpen_ball.mem_nhds h0))
    (by rw [K.one]; rfl) ?_ ?_ ?_ (M1 i) m.1 m.2.1 m.2.2
  · have d := (((K.smooth p).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    rw [K.flat] at d
    exact (((ContinuousLinearMap.restrictScalarsL ℂ K.E K.E ℝ ℝ).hasFDerivAt.comp 0 d).congr_fderiv (ContinuousLinearMap.comp_zero _)).fderiv
  · filter_upwards [oU.mem_nhds yU,fderiv_holo (hφ.of_le two_inf)] with z hz h u w
    have a : ∀ u, adj u (fderiv ℝ φ z) = ContinuousLinearMap.adjoint (fderiv ℂ φ z) u := fun u => ext_inner_right ℝ fun x => by
      rw [adj_inner,h,real_inner_def,real_inner_def,ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [a,a,law z hz,real_inner_def,real_inner_def,ContinuousLinearMap.adjoint_inner_right]; rfl
  · intro u
    have := (s.net.mild i).low x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx)) u
    rw [φy]; exact this
end HarmonicMaps
