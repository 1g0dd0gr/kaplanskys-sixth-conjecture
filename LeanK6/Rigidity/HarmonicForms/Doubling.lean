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

public import LeanK6.Rigidity.HarmonicForms.Frame
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

set_option autoImplicit false

/-! §4.1. A maximum principle for functions of two points. If a function
of two points vanishes on the diagonal and is a subsolution for every
coupling of the second order operator with itself, then it is bounded by
a multiple of the distance. It gives the gradient estimates for the
linear equations and for the harmonic metrics. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric
open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem twice_sq (z d : W) : Twice (fun t : ℝ => ‖z+t • d‖^2) (2*⟪z,d⟫) (2*‖d‖^2) := by
  have e : (fun t : ℝ => ‖z+t • d‖^2) = fun t => ‖z‖^2+2*⟪z,d⟫*t+‖d‖^2*(t*t) := by
    funext t
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; ring
  rw [e]
  have h := ((Twice.const (‖z‖^2)).add (Twice.id.const_smul (2*⟪z,d⟫))).add
    ((Twice.id.mul Twice.id).const_smul (‖d‖^2))
  simp only [smul_eq_mul] at h
  convert h using 1 <;> ring

theorem twice_dist {z : W} (hz : z ≠ 0) (d : W) : Twice (fun t : ℝ => ‖z+t • d‖) (⟪z,d⟫/‖z‖)
    (‖d‖^2/‖z‖-⟪z,d⟫^2/‖z‖^3) := by
  have pz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := (twice_sq z d).sqrt (by simpa using pow_pos pz 2)
  simp only [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  · field_simp
  · field_simp; ring

/-- The comparison function of the doubling argument along a line. -/
theorem twice_model (K r M G : ℝ) {x y c : W} (h : x ≠ y) (ξ η : W) :
    ∃ b, Twice (fun t : ℝ => K*(‖x+t • ξ-(y+t • η)‖-‖x+t • ξ-(y+t • η)‖^2/(2*r))+
        4*M/r^2*(‖x+t • ξ-c‖^2+‖y+t • η-c‖^2)+G) b
      (K*(‖ξ-η‖^2/‖x-y‖-⟪x-y,ξ-η⟫^2/‖x-y‖^3-‖ξ-η‖^2/r)+8*M/r^2*(‖ξ‖^2+‖η‖^2)) := by
  have e₁ : ∀ t : ℝ, x+t • ξ-(y+t • η) = (x-y)+t • (ξ-η) := fun t => by module
  have e₂ : ∀ t : ℝ, x+t • ξ-c = (x-c)+t • ξ := fun t => by module
  have e₃ : ∀ t : ℝ, y+t • η-c = (y-c)+t • η := fun t => by module
  simp only [e₁,e₂,e₃]
  have h₁ := ((twice_dist (sub_ne_zero.mpr h) (ξ-η)).sub
    ((twice_sq (x-y) (ξ-η)).const_smul (1/(2*r)))).const_smul K
  have h₂ := ((twice_sq (x-c) ξ).add (twice_sq (y-c) η)).const_smul (4*M/r^2)
  have h₃ := (h₁.add h₂).add (Twice.const G)
  simp only [smul_eq_mul] at h₃
  have g := h₃.congr (g := fun t : ℝ => K*(‖x-y+t • (ξ-η)‖-‖x-y+t • (ξ-η)‖^2/(2*r))+
      4*M/r^2*(‖x-c+t • ξ‖^2+‖y-c+t • η‖^2)+G) (Eventually.of_forall fun t => by ring)
  have s : K*(‖ξ-η‖^2/‖x-y‖-⟪x-y,ξ-η⟫^2/‖x-y‖^3-1/(2*r)*(2*‖ξ-η‖^2))+
      4*M/r^2*(2*‖ξ‖^2+2*‖η‖^2)+0 =
      K*(‖ξ-η‖^2/‖x-y‖-⟪x-y,ξ-η⟫^2/‖x-y‖^3-‖ξ-η‖^2/r)+8*M/r^2*(‖ξ‖^2+‖η‖^2) := by
    by_cases hr : r = 0
    · subst hr; simp
    · field_simp; ring
  rw [s] at g
  exact ⟨_,g⟩

/-- Coefficients between 3/4 and 5/4 with a small Lipschitz constant. -/
structure Calm (a : W → W →L[ℝ] W) (c : W) (r Λ : ℝ) : Prop where
  symm : ∀ x ∈ closedBall c r, ∀ v w, ⟪a x v,w⟫ = ⟪v,a x w⟫
  low : ∀ x ∈ closedBall c r, ∀ v, 3/4*‖v‖^2 ≤ ⟪a x v,v⟫
  up : ∀ x ∈ closedBall c r, ∀ v, ⟪a x v,v⟫ ≤ 5/4*‖v‖^2
  lip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ∀ v,
    ⟪a y v-a x v,v⟫ ≤ Λ*‖x-y‖*‖v‖^2
  nonneg : 0 ≤ Λ
  small : 6*Λ*finrank ℝ W*r ≤ 1

/-- The function of two points is a subsolution up to `F` for every
coupling of the operator with coefficients `a` with itself. -/
def Coupled (a : W → W →L[ℝ] W) (L : W → W → ℝ) (c : W) (r F : ℝ) : Prop :=
  ∀ x ∈ ball c r, ∀ y ∈ ball c r, x ≠ y → ∀ (κ : Type) [Fintype κ] (ξ η : κ → W),
    Frame (a x) ξ → Frame (a y) η → ∀ (Φ : W → W → ℝ) (b s : κ → ℝ), Φ x y = L x y →
    (∀ᶠ p in 𝓝 (x,y), L p.1 p.2 ≤ Φ p.1 p.2) →
    (∀ k, Twice (fun t => Φ (x+t • ξ k) (y+t • η k)) (b k) (s k)) → -F ≤ ∑ k, s k

/-- The coupling by reflection in the line through two points. -/
theorem exists_coupling {a : W → W →L[ℝ] W} {c : W} {r Λ : ℝ} (h : Calm a c r Λ) {x y : W}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) (ne : x ≠ y) :
    ∃ (κ : Type) (_ : Fintype κ) (ξ η : κ → W), Frame (a x) ξ ∧ Frame (a y) η ∧
      ∀ K, 0 ≤ K → 0 < r →
        ∑ k, K*(‖ξ k-η k‖^2/‖x-y‖-⟪x-y,ξ k-η k⟫^2/‖x-y‖^3-‖ξ k-η k‖^2/r) ≤
          -K/r+3*K*Λ*finrank ℝ W := by
  classical
  set N := finrank ℝ W
  set e := stdOrthonormalBasis ℝ W
  set z := x-y with hz
  have z0 : z ≠ 0 := sub_ne_zero.mpr ne
  have pz : 0 < ‖z‖ := norm_pos_iff.mpr z0
  obtain ⟨n,zn,n1⟩ : ∃ n : W, z = ‖z‖ • n ∧ ‖n‖ = 1 := ⟨‖z‖⁻¹ • z,
    by rw [smul_smul,mul_inv_cancel₀ pz.ne',one_smul],
    by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pz.ne']⟩
  have nn : ⟪n,n⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq,n1,one_pow]
  have N1 : (1 : ℝ) ≤ N := by
    have : 0 < N := finrank_pos_iff_exists_ne_zero.mpr ⟨z,z0⟩
    exact_mod_cast this
  have s2 : ‖z‖ ≤ 2*r := by
    have h₁ := mem_closedBall_iff_norm.mp hx
    have h₂ := mem_closedBall_iff_norm.mp hy
    calc ‖z‖ = ‖(x-c)-(y-c)‖ := by rw [hz]; congr 1; abel
      _ ≤ ‖x-c‖+‖y-c‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have Λs : Λ*‖z‖ ≤ 1/3 := by
    have r0 : 0 ≤ r := by linarith [norm_nonneg z]
    have h₁ : Λ*‖z‖ ≤ Λ*(2*r) := mul_le_mul_of_nonneg_left s2 h.nonneg
    have h₂ : Λ*r ≤ N*(Λ*r) := le_mul_of_one_le_left (mul_nonneg h.nonneg r0) N1
    have := h.small
    nlinarith
  have Λs0 : 0 ≤ Λ*‖z‖ := mul_nonneg h.nonneg pz.le
  -- the common part, the rest at the first point and the rest at the second point
  obtain ⟨f,hf⟩ := exists_frame (q := a x-(1/2 : ℝ)^2 • 1-(√(Λ*‖z‖))^2 • 1) (fun v w => by
      simp only [sub_apply,smul_apply,
        one_apply_eq_self,inner_sub_left,inner_sub_right,real_inner_smul_left,
        real_inner_smul_right,h.symm x hx]) (fun v => by
      simp only [sub_apply,smul_apply,
        one_apply_eq_self,inner_sub_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,Real.sq_sqrt Λs0]
      nlinarith [h.low x hx v,sq_nonneg ‖v‖])
  obtain ⟨m,hm⟩ := exists_frame (q := a y-a x+(√(Λ*‖z‖))^2 • 1) (fun v w => by
      simp only [sub_apply,add_apply,
        smul_apply,one_apply_eq_self,inner_sub_left,inner_add_left,
        inner_add_right,inner_sub_right,real_inner_smul_left,
        real_inner_smul_right,h.symm x hx,h.symm y hy]) (fun v => by
      simp only [sub_apply,add_apply,
        smul_apply,one_apply_eq_self,inner_add_left,
        real_inner_smul_left,real_inner_self_eq_norm_sq,Real.sq_sqrt Λs0]
      have := h.lip y hy x hx v
      rw [norm_sub_rev y x,← hz,← neg_sub (a y v),inner_neg_left] at this
      linarith)
  have refl : Frame (1 : W →L[ℝ] W) (fun j => e j-(2*⟪e j,n⟫) • n) := fun v => by
    have e₁ : ∀ j, ⟪e j-(2*⟪e j,n⟫) • n,v⟫ = ⟪e j,v-(2*⟪n,v⟫) • n⟫ := fun j => by
      rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]; ring
    simp_rw [e₁,smul_sub,Finset.sum_sub_distrib]
    rw [e.sum_repr']
    have e₂ : ∑ j, ⟪e j,v-(2*⟪n,v⟫) • n⟫ • (2*⟪e j,n⟫) • n =
        (2*⟪v-(2*⟪n,v⟫) • n,n⟫) • n := by
      simp_rw [smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      rw [← e.sum_inner_mul_inner (v-(2*⟪n,v⟫) • n) n,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (e j) (v-(2*⟪n,v⟫) • n)]; ring
    rw [e₂,inner_sub_left,real_inner_smul_left,nn,real_inner_comm n v]
    change _ = v
    module
  have base : Frame (1 : W →L[ℝ] W) e := frame_basis e
  refine ⟨(Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N),inferInstance,
    Sum.elim (Sum.elim (fun j => (1/2 : ℝ) • e j) f) (Sum.elim (fun j => √(Λ*‖z‖) • e j) fun _ => 0),
    Sum.elim (Sum.elim (fun j => (1/2 : ℝ) • (e j-(2*⟪e j,n⟫) • n)) f)
      (Sum.elim (fun _ => 0) m),?_,?_,?_⟩
  · have := ((base.scale (1/2)).add hf).add ((base.scale (√(Λ*‖z‖))).add (frame_zero (κ := Fin N)))
    convert this using 1
    abel
  · have := ((refl.scale (1/2)).add hf).add ((frame_zero (κ := Fin N)).add hm)
    convert this using 1
    abel
  · intro K hK hr
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sub_self,norm_zero,sub_zero,zero_sub,
      norm_neg,inner_zero_right,inner_neg_right,neg_sq]
    -- the reflected part
    have p₁ : ∑ j, K*(‖(1/2 : ℝ) • e j-(1/2 : ℝ) • (e j-(2*⟪e j,n⟫) • n)‖^2/‖z‖-
        ⟪z,(1/2 : ℝ) • e j-(1/2 : ℝ) • (e j-(2*⟪e j,n⟫) • n)⟫^2/‖z‖^3-
        ‖(1/2 : ℝ) • e j-(1/2 : ℝ) • (e j-(2*⟪e j,n⟫) • n)‖^2/r) = -K/r := by
      have d : ∀ j, (1/2 : ℝ) • e j-(1/2 : ℝ) • (e j-(2*⟪e j,n⟫) • n) = ⟪e j,n⟫ • n := fun j => by
        module
      have t : ∀ j, K*(‖⟪e j,n⟫ • n‖^2/‖z‖-⟪z,⟪e j,n⟫ • n⟫^2/‖z‖^3-‖⟪e j,n⟫ • n‖^2/r) =
          -K/r*⟪e j,n⟫^2 := fun j => by
        have e₁ : ‖⟪e j,n⟫ • n‖^2 = ⟪e j,n⟫^2 := by
          rw [norm_smul,n1,mul_one,Real.norm_eq_abs,sq_abs]
        have e₂ : ⟪z,⟪e j,n⟫ • n⟫ = ‖z‖*⟪e j,n⟫ := by
          conv_lhs => rw [zn]
          rw [real_inner_smul_left,real_inner_smul_right,nn,mul_one]
        rw [e₁,e₂]
        field_simp; ring
      simp_rw [d,t]
      rw [← Finset.mul_sum]
      have : ∑ j, ⟪e j,n⟫^2 = (1 : ℝ) := by
        rw [← nn,← e.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_comm n (e j)]; ring
      rw [this,mul_one]
    -- the remaining parts
    have q : ∀ d : W, K*(‖d‖^2/‖z‖-⟪z,d⟫^2/‖z‖^3-‖d‖^2/r) ≤ K/‖z‖*‖d‖^2 := fun d => by
      have : 0 ≤ ⟪z,d⟫^2/‖z‖^3 := by positivity
      have : 0 ≤ ‖d‖^2/r := by positivity
      calc _ ≤ K*(‖d‖^2/‖z‖) := mul_le_mul_of_nonneg_left (by linarith) hK
        _ = _ := by ring
    have p₂ : ∑ j, K*(‖√(Λ*‖z‖) • e j‖^2/‖z‖-⟪z,√(Λ*‖z‖) • e j⟫^2/‖z‖^3-
        ‖√(Λ*‖z‖) • e j‖^2/r) ≤ K*Λ*N := by
      refine (Finset.sum_le_sum fun j _ => q _).trans ?_
      have t : ∀ j, K/‖z‖*‖√(Λ*‖z‖) • e j‖^2 = K*Λ := fun j => by
        rw [norm_smul,e.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt Λs0]
        field_simp
      simp_rw [t]
      simp [mul_comm]
      rfl
    have p₃ : ∑ j, K*(‖m j‖^2/‖z‖-⟪z,m j⟫^2/‖z‖^3-‖m j‖^2/r) ≤ 2*K*Λ*N := by
      refine (Finset.sum_le_sum fun j _ => q _).trans ?_
      rw [← Finset.mul_sum]
      have b := hm.norm_sum (c := 2*(Λ*‖z‖)) (fun v => by
        simp only [sub_apply,add_apply,
          smul_apply,one_apply_eq_self,inner_add_left,
          real_inner_smul_left,real_inner_self_eq_norm_sq,Real.sq_sqrt Λs0]
        have := h.lip x hx y hy v
        linarith)
      calc K/‖z‖*∑ j, ‖m j‖^2 ≤ K/‖z‖*(N*(2*(Λ*‖z‖))) :=
            mul_le_mul_of_nonneg_left b (by positivity)
        _ = _ := by field_simp
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,sub_zero,mul_zero,
      Finset.sum_const_zero,add_zero]
    rw [p₁]
    linarith [p₂,p₃]

/-- The doubling estimate with a free constant. -/
theorem doubling_aux {a : W → W →L[ℝ] W} {L : W → W → ℝ} {c : W} {r Λ M F K : ℝ}
    (h : Calm a c r Λ) (hr : 0 < r) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (cont : ContinuousOn (fun p : W × W => L p.1 p.2) (closedBall c r ×ˢ closedBall c r))
    (diag : ∀ x ∈ closedBall c r, L x x ≤ 0)
    (bound : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, L x y ≤ M)
    (sub : Coupled a L c r F) (hK : 2*r*F+40*M*finrank ℝ W/r < K) :
    ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      L x y ≤ K*(‖x-y‖-‖x-y‖^2/(2*r))+4*M/r^2*(‖x-c‖^2+‖y-c‖^2) := by
  have K0 : 0 < K := lt_of_le_of_lt (by positivity) hK
  set T : W → W → ℝ := fun x y => K*(‖x-y‖-‖x-y‖^2/(2*r))+4*M/r^2*(‖x-c‖^2+‖y-c‖^2) with hT
  have T0 : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      4*M/r^2*(‖x-c‖^2+‖y-c‖^2) ≤ T x y := fun x hx y hy => by
    have s2 : ‖x-y‖ ≤ 2*r := by
      have h₁ := mem_closedBall_iff_norm.mp hx
      have h₂ := mem_closedBall_iff_norm.mp hy
      calc ‖x-y‖ = ‖(x-c)-(y-c)‖ := by congr 1; abel
        _ ≤ ‖x-c‖+‖y-c‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have : 0 ≤ ‖x-y‖-‖x-y‖^2/(2*r) := by
      have : ‖x-y‖^2/(2*r) ≤ ‖x-y‖ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (x-y)]
      linarith
    have := mul_nonneg K0.le this
    simp only [hT]; linarith
  by_contra! hc
  obtain ⟨x₁,hx₁,y₁,hy₁,h₁⟩ := hc
  have Tc : Continuous fun p : W × W => T p.1 p.2 := by
    simp only [hT]; fun_prop
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmax⟩ := ((isCompact_closedBall c r).prod
    (isCompact_closedBall c r)).exists_isMaxOn ⟨(x₁,y₁),hx₁,hy₁⟩ (cont.sub Tc.continuousOn)
  have pos : 0 < L x y-T x y := lt_of_lt_of_le (sub_pos.mpr h₁) (hmax (a := (x₁,y₁)) ⟨hx₁,hy₁⟩)
  have ne : x ≠ y := by
    rintro rfl
    have h₁ := diag x hx
    have h₂ := T0 x hx x hx
    have : 0 ≤ 4*M/r^2*(‖x-c‖^2+‖x-c‖^2) := by positivity
    linarith
  -- the maximum is attained inside
  have inside : ‖x-c‖ < r ∧ ‖y-c‖ < r := by
    have e : 4*M/r^2*(‖x-c‖^2+‖y-c‖^2) < M := lt_of_le_of_lt (T0 x hx y hy)
      (lt_of_lt_of_le (sub_pos.mp pos) (bound x hx y hy))
    have key : ∀ s : ℝ, r ≤ s → M ≤ 4*M/r^2*s^2 := fun s hs => by
      have : r^2 ≤ s^2 := pow_le_pow_left₀ hr.le hs 2
      calc M ≤ 4*M := by linarith
        _ = 4*M/r^2*r^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have nn : (0 : ℝ) ≤ 4*M/r^2 := by positivity
    constructor
    · by_contra! g
      have := key _ g
      nlinarith [mul_nonneg nn (sq_nonneg ‖y-c‖)]
    · by_contra! g
      have := key _ g
      nlinarith [mul_nonneg nn (sq_nonneg ‖x-c‖)]
  have hx' : x ∈ ball c r := mem_ball_iff_norm.mpr inside.1
  have hy' : y ∈ ball c r := mem_ball_iff_norm.mpr inside.2
  obtain ⟨κ,_,ξ,η,fξ,fη,hs⟩ := exists_coupling h hx hy ne
  choose b hb using fun k => twice_model K r M (L x y-T x y) (c := c) ne (ξ k) (η k)
  have touch : ∀ᶠ p in 𝓝 (x,y), L p.1 p.2 ≤ T p.1 p.2+(L x y-T x y) := by
    have o : ball c r ×ˢ ball c r ∈ 𝓝 (x,y) :=
      prod_mem_nhds (isOpen_ball.mem_nhds hx') (isOpen_ball.mem_nhds hy')
    filter_upwards [o] with p hp
    have := hmax (a := p) ⟨ball_subset_closedBall hp.1,ball_subset_closedBall hp.2⟩
    change L p.1 p.2-T p.1 p.2 ≤ L x y-T x y at this
    linarith
  have main := sub x hx' y hy' ne κ ξ η fξ fη (fun u v => T u v+(L x y-T x y)) b _
    (by ring) touch hb
  rw [Finset.sum_add_distrib,← Finset.mul_sum (f := fun k => ‖ξ k‖^2+‖η k‖^2),
    Finset.sum_add_distrib (f := fun k => ‖ξ k‖^2)] at main
  have n₁ := fξ.norm_sum (h.up x hx)
  have n₂ := fη.norm_sum (h.up y hy)
  have s₁ := hs K K0.le hr
  set N : ℝ := (finrank ℝ W : ℝ)
  have s₂ : 8*M/r^2*(∑ k, ‖ξ k‖^2+∑ k, ‖η k‖^2) ≤ 20*M*N/r^2 := by
    calc _ ≤ 8*M/r^2*(N*(5/4)+N*(5/4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have s₃ : 3*K*Λ*N ≤ K/(2*r) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h.small K0.le
    linarith
  have s₄ : K/r = K/(2*r)+K/(2*r) := by field_simp; ring
  have s₅ : K/(2*r) ≤ F+20*M*N/r^2 := by
    have : -K/r = -(K/r) := by ring
    linarith
  rw [div_le_iff₀ (by positivity)] at s₅
  have s₆ : (F+20*M*N/r^2)*(2*r) = 2*r*F+40*M*N/r := by field_simp; ring
  linarith

/-- The doubling estimate. -/
theorem doubling {a : W → W →L[ℝ] W} {L : W → W → ℝ} {c : W} {r Λ M F : ℝ}
    (h : Calm a c r Λ) (hr : 0 < r) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (cont : ContinuousOn (fun p : W × W => L p.1 p.2) (closedBall c r ×ˢ closedBall c r))
    (diag : ∀ x ∈ closedBall c r, L x x ≤ 0)
    (bound : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, L x y ≤ M)
    (sub : Coupled a L c r F) : ∀ x ∈ closedBall c r,
      L x c ≤ (2*r*F+(40*finrank ℝ W+4)*M/r)*‖x-c‖ := by
  intro x hx
  have cc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have xr := mem_closedBall_iff_norm.mp hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have p : 0 < ‖x-c‖+1 := by positivity
  have h₁ := doubling_aux h hr hM hF cont diag bound sub
    (K := 2*r*F+40*M*finrank ℝ W/r+ε/(‖x-c‖+1)) (by linarith [div_pos hε p]) x hx c cc
  rw [sub_self,norm_zero,zero_pow two_ne_zero,add_zero] at h₁
  refine h₁.trans ?_
  set s := ‖x-c‖
  have s0 : 0 ≤ s := norm_nonneg _
  have K0 : 0 ≤ 2*r*F+40*M*finrank ℝ W/r+ε/(s+1) := by positivity
  have e₁ : (2*r*F+40*M*finrank ℝ W/r+ε/(s+1))*(s-s^2/(2*r)) ≤
      (2*r*F+40*M*finrank ℝ W/r+ε/(s+1))*s :=
    mul_le_mul_of_nonneg_left (by have : 0 ≤ s^2/(2*r) := by positivity
                                  linarith) K0
  have e₂ : 4*M/r^2*s^2 ≤ 4*M/r*s := by
    have : 4*M/r^2*s^2 = 4*M/r*s*(s/r) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hr).mpr xr)
  have e₃ : ε/(s+1)*s ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    nlinarith
  have e₄ : (2*r*F+(40*finrank ℝ W+4)*M/r)*s =
      (2*r*F+40*M*finrank ℝ W/r)*s+4*M/r*s := by ring
  rw [e₄]
  nlinarith

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
