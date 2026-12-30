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

public import LeanK6.Rigidity.HarmonicForms.Holo
public import LeanK6.Rigidity.HarmonicForms.Solve
public import LeanK6.Rigidity.HarmonicForms.Glue

@[expose] public section

set_option autoImplicit false

/-! §4.1. A proper cocompact action by holomorphic isometries on a connected
Kähler manifold. The manifold is given by a normal holomorphic chart at
every point: in this chart the metric agrees with the constant one up to
second order at the centre. The inverse of the metric is recorded. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

/-- A Kähler manifold with a proper cocompact action by holomorphic isometries. -/
structure ClosedHermitianForm (Γ X : Type) [Group Γ] [MulAction Γ X] where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [fin : FiniteDimensional ℂ E]
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  [conn : PreconnectedSpace X]
  /-- The chart at a point. -/
  c : X → E → X
  r : X → ℝ
  /-- The inverse of the metric in the chart. -/
  a : X → E → E →L[ℂ] E
  pos : ∀ p, 0 < r p
  centre : ∀ p, c p 0 = p
  chart : ∀ p, Rotations ℂ (c p) (r p)
  cont : ∀ p, ContinuousOn (c p) (ball 0 (r p))
  image : ∀ p, ∀ U ⊆ ball (0 : E) (r p), IsOpen U → IsOpen (c p '' U)
  smooth : ∀ p, ContDiffOn ℝ ∞ (a p) (ball 0 (r p))
  symm : ∀ p, ∀ x ∈ ball (0 : E) (r p), ∀ v w, Inner.inner ℂ (a p x v) w = Inner.inner ℂ v (a p x w)
  posdef : ∀ p, ∀ x ∈ ball (0 : E) (r p), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (a p x v) v).re
  one : ∀ p, a p 0 = 1
  flat : ∀ p, fderiv ℝ (a p) 0 = 0
  change : ∀ p q (g : Γ), ∀ x ∈ ball (0 : E) (r p), ∀ y ∈ ball (0 : E) (r q), c q y = g • c p x →
    ∃ (φ : E → E) (N : Set E), IsOpen N ∧ y ∈ N ∧ N ⊆ ball 0 (r q) ∧ φ y = x ∧
      ContDiffOn ℂ ∞ φ N ∧ MapsTo φ N (ball 0 (r p)) ∧ (∀ z ∈ N, c q z = g • c p (φ z)) ∧
      ∀ z ∈ N, a p (φ z) = (fderiv ℂ φ z).comp
        ((a q z).comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z)))
  proper : ∀ K : Set X, IsCompact K → {g : Γ | ∃ p ∈ K, g • p ∈ K}.Finite
  compact : ∃ K : Set X, IsCompact K ∧ ∀ p, ∃ g : Γ, g • p ∈ K

attribute [instance] ClosedHermitianForm.normed ClosedHermitianForm.inner ClosedHermitianForm.fin

theorem ClosedHermitianForm.inj {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)
    (p : X) [Subsingleton (K.chart p).G] : InjOn (K.c p) (ball 0 (K.r p)) := by
  intro x hx y hy k
  obtain ⟨a,rfl⟩ := (K.chart p).orbit _ hx _ hy k
  rw [Subsingleton.elim a 1,(K.chart p).unit]

section Scale
variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of a function after a change of scale. -/
theorem norm_scale {f : W → V} {δ : ℝ} (hδ : 0 < δ) {U : Set W} (oU : IsOpen U)
    {x : W} (hx : δ • x ∈ U) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun x => f (δ • x)) x‖ ≤ δ^i*‖iteratedFDeriv ℝ i f (δ • x)‖ := by
  let g : W ≃L[ℝ] W := ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne')
  have ge : ∀ x, g x = δ • x := fun x => rfl
  have oU' : IsOpen (g ⁻¹' U) := oU.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right f oU.uniqueDiffOn (x := x) hx i
  rw [iteratedFDerivWithin_of_isOpen _ oU' hx,
    iteratedFDerivWithin_of_isOpen _ oU (show g x ∈ U from hx)] at h
  have e : (f ∘ g) = fun x => f (δ • x) := rfl
  rw [e] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm,ge]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ i) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v => ?_
  change ‖δ • v‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]

/-- A function vanishing at the origin becomes small with all derivatives. -/
theorem below_scale [ProperSpace W] {f : W → V} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) (f0 : f 0 = 0) (k : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ C, 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 1 → δ*ρ ≤ r/2 →
      Below k (closedBall 0 ρ) (fun x => f (δ • x)) (C*δ) := by
  have sub : closedBall (0 : W) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : W) (r/2)) isOpen_ball sub hf (k+1)
  have M0 := zero_le_one.trans M1
  refine ⟨M*ρ,by positivity,fun δ δ0 δ1 hδ j hj x hx => ?_⟩
  have xρ : ‖x‖ ≤ ρ := by simpa using hx
  have mem : δ • x ∈ closedBall (0 : W) (r/2) := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos δ0]
    exact (mul_le_mul_of_nonneg_left xρ δ0.le).trans hδ
  rcases Nat.eq_zero_or_pos j with rfl | pj
  · rw [norm_iteratedFDeriv_zero]
    have c := (convex_closedBall (0 : W) (r/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := f) (C := M) (fun y hy => (hf.contDiffAt (isOpen_ball.mem_nhds (sub hy))).differentiableAt
        (by simp)) (fun y hy => (below_succ.mp hM).2.point hy)
        (mem_closedBall_self (by linarith)) mem
    rw [f0,sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos δ0] at c
    calc ‖f (δ • x)‖ ≤ M*(δ*‖x‖) := c
      _ ≤ M*(δ*ρ) := by gcongr
      _ = _ := by ring
  · refine (norm_scale δ0 isOpen_ball (sub mem) j).trans ?_
    have h₁ := hM j (by omega) _ mem
    have h₂ : δ^j ≤ δ := by
      calc δ^j ≤ δ^1 := pow_le_pow_of_le_one δ0.le δ1 pj
        _ = δ := pow_one _
    calc δ^j*‖iteratedFDeriv ℝ j f (δ • x)‖ ≤ δ*M := mul_le_mul h₂ h₁ (norm_nonneg _) δ0.le
      _ ≤ M*ρ*δ := by nlinarith [mul_nonneg M0 δ0.le]

/-- The product of a scalar function and a vector function. -/
theorem below_product (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {B U : Set W} (_ : IsOpen U) (_ : B ⊆ U) {θ : W → ℝ} {f : W → V} {M M' : ℝ},
      ContDiffOn ℝ ∞ θ U → ContDiffOn ℝ ∞ f U → Below k B θ M → Below k B f M' →
        Below k B (fun x => θ x • f x) (C*(M*M')) := by
  let T : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨‖T‖*2^k,by positivity,?_⟩
  intro B U oU hU θ f M M' hθ hf h h'
  exact (Below.bilin oU hU T hθ hf h h').mono le_rfl subset_rfl (le_of_eq (by ring))
end Scale

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)

/-- A bump function which is one on the ball of radius 7/2. -/
def bump₃ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : ContDiffBump (0 : W) :=
  ⟨7/2,4,by norm_num,by norm_num⟩

theorem bump₃_off {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {x : W} (hx : x ∉ closedBall (0 : W) 4) : bump₃ W x = 0 := by
  refine (bump₃ W).zero_of_le_dist ?_
  rw [mem_closedBall,not_le] at hx; exact hx.le

/-- The deviation of the metric from the constant one in a small chart, cut off. -/
def dev (p : X) (δ : ℝ) (x : K.E) : K.E →L[ℝ] K.E := bump₃ K.E x • (re (K.a p (δ • x))-1)

theorem re_smooth (p : X) : ContDiffOn ℝ ∞ (fun x => re (K.a p x)) (ball 0 (K.r p)) :=
  (ContinuousLinearMap.restrictScalarsL ℂ K.E K.E ℝ ℝ).contDiff.comp_contDiffOn (K.smooth p)

theorem dev_off {p : X} {δ : ℝ} {x : K.E} (hx : x ∉ closedBall (0 : K.E) 4) : K.dev p δ x = 0 := by
  rw [dev,bump₃_off hx,zero_smul]

theorem scaled_mem {r δ R : ℝ} (hδ : 0 < δ) (hR : δ*R ≤ r) {x : K.E} (hx : x ∈ ball (0 : K.E) R) :
    δ • x ∈ ball (0 : K.E) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hx hδ) hR

theorem scaled_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : K.E → V}
    {r δ R : ℝ} (hδ : 0 < δ) (hR : δ*R ≤ r) (hf : ContDiffOn ℝ ∞ f (ball 0 r)) :
    ContDiffOn ℝ ∞ (fun x => f (δ • x)) (ball 0 R) :=
  hf.comp (contDiff_const.smul contDiff_id).contDiffOn fun _ hx => K.scaled_mem hδ hR hx

theorem exists_radius (p : X) (J : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ 10*δ ≤ K.r p ∧
    ContDiff ℝ ∞ (K.dev p δ) ∧ Below J univ (K.dev p δ) ε := by
  have four : closedBall (0 : K.E) 4 ⊆ ball 0 10 := closedBall_subset_ball (by norm_num)
  have hf : ContDiffOn ℝ ∞ (fun z => re (K.a p z)-1) (ball 0 (K.r p)) :=
    (K.re_smooth p).sub contDiffOn_const
  obtain ⟨C,C0,hC⟩ := below_scale (K.pos p) hf (by rw [K.one]; exact sub_self _) J
    (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : K.E) 4) isOpen_ball four
    ((bump₃ K.E).contDiff.contDiffOn) J
  have M0 := zero_le_one.trans M1
  have r0 := K.pos p
  obtain ⟨P,P0,hP⟩ := below_product (W := K.E) (K.E →L[ℝ] K.E) J
  set D := P*M*C
  have D0 : 0 ≤ D := by positivity
  set δ := min (min 1 (K.r p/10)) (ε/(D+1))
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have δr : δ ≤ K.r p/10 := (min_le_left _ _).trans (min_le_right _ _)
  have δε : δ ≤ ε/(D+1) := min_le_right _ _
  have δ10 : δ*10 ≤ K.r p := by linarith
  have sm := K.scaled_smooth δ0 δ10 hf
  have off : ∀ {x : K.E}, x ∉ closedBall (0 : K.E) 4 → K.dev p δ =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using K.dev_off hy
  refine ⟨δ,δ0,by linarith,contDiff_iff_contDiffAt.mpr fun x => ?_,fun j hj x _ => ?_⟩
  · by_cases hx : x ∈ closedBall (0 : K.E) 4
    · exact (bump₃ K.E).contDiff.contDiffAt.smul (sm.contDiffAt (isOpen_ball.mem_nhds (four hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (off hx)
  · by_cases hx : x ∈ closedBall (0 : K.E) 4
    · have b := hP isOpen_ball four (bump₃ K.E).contDiff.contDiffOn sm hM
        (hC δ δ0 δ1 (by linarith)) j hj x hx
      refine b.trans ?_
      calc P*(M*(C*δ)) = D*δ := by ring
        _ ≤ D*(ε/(D+1)) := by gcongr
        _ = ε*(D/(D+1)) := by ring
        _ ≤ ε*1 := by
            have : D/(D+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            gcongr
        _ = ε := mul_one _
    · rw [((off hx).iteratedFDeriv ℝ j).self_of_nhds]
      have : iteratedFDeriv ℝ j (fun _ : K.E => (0 : K.E →L[ℝ] K.E)) x = 0 := by simp
      rw [this,norm_zero]; exact hε.le

theorem dev_symm {p : X} {δ : ℝ} (hδ : 0 < δ) (h10 : 10*δ ≤ K.r p) (x v w : K.E) :
    ⟪K.dev p δ x v,w⟫ = ⟪v,K.dev p δ x w⟫ := by
  by_cases hx : x ∈ closedBall (0 : K.E) 4
  · have hx' : δ • x ∈ ball (0 : K.E) (K.r p) := K.scaled_mem hδ (R := 10) (by linarith)
      (closedBall_subset_ball (by norm_num) hx)
    have s : ⟪re (K.a p (δ • x)) v,w⟫ = ⟪v,re (K.a p (δ • x)) w⟫ :=
      congrArg Complex.re (K.symm p _ hx' v w)
    change ⟪bump₃ K.E x • (re (K.a p (δ • x)) v-v),w⟫ = ⟪v,bump₃ K.E x • (re (K.a p (δ • x)) w-w)⟫
    rw [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,s]
  · rw [K.dev_off hx]
    change ⟪(0 : K.E),w⟫ = ⟪v,(0 : K.E)⟫
    rw [inner_zero_left,inner_zero_right]

/-- Small deviations give mild coefficients. -/
theorem dev_mild {p : X} {δ : ℝ} (hδ : 0 < δ) (h10 : 10*δ ≤ K.r p)
    (sm : ContDiff ℝ ∞ (K.dev p δ)) (b : Below 1 univ (K.dev p δ) (1/4)) :
    Mild (fun x => 1+K.dev p δ x) univ 1 := by
  have small : ∀ x v, |⟪K.dev p δ x v,v⟫| ≤ 1/4*‖v‖^2 := fun x v => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖K.dev p δ x v‖*‖v‖ ≤ ‖K.dev p δ x‖*‖v‖*‖v‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1/4*‖v‖*‖v‖ := by
          have := b.point (mem_univ x)
          gcongr
      _ = _ := by ring
  have e : ∀ x v w, ⟪(1+K.dev p δ x) v,w⟫ = ⟪v,w⟫+⟪K.dev p δ x v,w⟫ := fun x v w =>
    inner_add_left _ _ _
  refine ⟨fun x _ v w => ?_,fun x _ v => ?_,fun x _ v => ?_,fun x _ y _ v => ?_,zero_le_one⟩
  · rw [e,K.dev_symm hδ h10]; exact (inner_add_right _ _ _).symm
  · rw [e,real_inner_self_eq_norm_sq]
    have := (abs_le.mp (small x v)).1
    linarith
  · rw [e,real_inner_self_eq_norm_sq]
    have := (abs_le.mp (small x v)).2
    linarith
  · have l : ‖K.dev p δ y-K.dev p δ x‖ ≤ 1/4*‖y-x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => sm.contDiffAt.differentiableAt (by simp))
        (fun z _ => (below_succ.mp b).2.point (mem_univ z)) (mem_univ x) (mem_univ y)
    have d : (1+K.dev p δ y) v-(1+K.dev p δ x) v = (K.dev p δ y-K.dev p δ x) v := by
      change (v+K.dev p δ y v)-(v+K.dev p δ x v) = K.dev p δ y v-K.dev p δ x v
      abel
    rw [d]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖(K.dev p δ y-K.dev p δ x) v‖*‖v‖ ≤ ‖K.dev p δ y-K.dev p δ x‖*‖v‖*‖v‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1/4*‖y-x‖*‖v‖*‖v‖ := by gcongr
      _ ≤ 1*‖x-y‖*‖v‖^2 := by
          rw [norm_sub_rev y x]
          have : 0 ≤ ‖x-y‖*‖v‖^2 := by positivity
          nlinarith

theorem dev_near {p : X} {δ : ℝ} {x : K.E} (hx : x ∈ ball (0 : K.E) (7/2)) :
    1+K.dev p δ x = re (K.a p (δ • x)) := by
  rw [dev,(bump₃ K.E).one_of_mem_closedBall (ball_subset_closedBall hx),one_smul,add_sub_cancel]
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
