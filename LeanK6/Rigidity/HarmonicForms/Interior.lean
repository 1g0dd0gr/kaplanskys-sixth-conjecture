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

public import LeanK6.Rigidity.HarmonicForms.Gradient
public import LeanK6.Rigidity.HarmonicForms.Size

@[expose] public section

set_option autoImplicit false

/-! §4.1. Interior estimates for all derivatives of a function in terms of
its image under a second order operator without first order terms. The
derivatives satisfy the differentiated equation, whose error terms are
absorbed by the small constant. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

universe u
variable {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

section Commute
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {U : Set W} (oU : IsOpen U)
include oU

theorem smooth_fderiv {u : W → V} (h : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (fderiv ℝ u) U :=
  h.fderiv_of_isOpen oU (by norm_num)

theorem smooth_hess {u : W → V} (h : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (hess u) U :=
  smooth_fderiv oU (smooth_fderiv oU h)

theorem smooth_at {u : W → V} (h : ContDiffOn ℝ ∞ u U) {x : W} (hx : x ∈ U) (n : ℕ) :
    ContDiffAt ℝ n u x := (h.contDiffAt (oU.mem_nhds hx)).of_le (by exact_mod_cast le_top)

/-- The third derivative is symmetric. -/
theorem third_symm {u : W → V} (h : ContDiffOn ℝ ∞ u U) {x : W} (hx : x ∈ U) (p q w : W) :
    fderiv ℝ (hess u) x w p q = hess (fderiv ℝ u) x p q w := by
  have h₁ : fderiv ℝ (hess u) x w p = fderiv ℝ (hess u) x p w :=
    hess_symm (smooth_at oU (smooth_fderiv oU h) hx 2) w p
  rw [h₁]
  have d : DifferentiableAt ℝ (hess u) x :=
    (smooth_at oU (smooth_hess oU h) hx 1).differentiableAt (by simp)
  have e : ∀ v w : W, HasFDerivAt (fun y => hess u y v w)
      (((ContinuousLinearMap.apply ℝ V w).comp (ContinuousLinearMap.apply ℝ (W →L[ℝ] V) v)).comp
        (fderiv ℝ (hess u) x)) x := fun v w =>
    ((ContinuousLinearMap.apply ℝ V w).comp
      (ContinuousLinearMap.apply ℝ (W →L[ℝ] V) v)).hasFDerivAt.comp x d.hasFDerivAt
  have s : (fun y => hess u y w q) =ᶠ[𝓝 x] fun y => hess u y q w := by
    filter_upwards [oU.mem_nhds hx] with y hy using hess_symm (smooth_at oU h hy 2) w q
  have := (e w q).unique ((e q w).congr_of_eventuallyEq s)
  exact congrArg (fun L : W →L[ℝ] V => L p) this

/-- The product of the second derivative of the function with the derivative
of the coefficients, for one vector. -/
def mix (a : W → W →L[ℝ] W) (u : W → V) (b x : W) : W →L[ℝ] V :=
  (fderiv ℝ (fun y => fderiv ℝ u y b) x).comp (fderiv ℝ (fun y => a y b) x)

theorem smooth_apply {V₁ V₂ : Type u} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {f : W → V₁ →L[ℝ] V₂} (hf : ContDiffOn ℝ ∞ f U)
    (b : V₁) : ContDiffOn ℝ ∞ (fun y => f y b) U := hf.clm_apply contDiffOn_const

theorem below_apply {V₁ V₂ : Type u} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {f : W → V₁ →L[ℝ] V₂} (hf : ContDiffOn ℝ ∞ f U)
    {B : Set W} (hU : B ⊆ U) {b : V₁} (hb : ‖b‖ ≤ 1) {k : ℕ} {M : ℝ} (h : Below k B f M) :
    Below k B (fun y => f y b) M := by
  have n : ‖ContinuousLinearMap.apply ℝ V₂ b‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      rw [one_mul]
      exact (T.le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  intro j hj x hx
  refine (h.map oU hU (ContinuousLinearMap.apply ℝ V₂ b) hf j hj x hx).trans ?_
  exact mul_le_of_le_one_left (h.nonneg hx) n

theorem smooth_mix {a : W → W →L[ℝ] W} {u : W → V} (ha : ContDiffOn ℝ ∞ a U)
    (h : ContDiffOn ℝ ∞ u U) (b : W) : ContDiffOn ℝ ∞ (mix a u b) U :=
  (smooth_fderiv oU (smooth_apply oU (smooth_fderiv oU h) b)).clm_comp
    (smooth_fderiv oU (smooth_apply oU ha b))

theorem below_mix {a : W → W →L[ℝ] W} {u : W → V} (ha : ContDiffOn ℝ ∞ a U)
    (h : ContDiffOn ℝ ∞ u U) {B : Set W} (hU : B ⊆ U) {b : W} (hb : ‖b‖ ≤ 1) {k : ℕ} {M M' : ℝ}
    (hM : Below (k+2) B u M) (hM' : Below (k+1) B a M') :
    Below k B (mix a u b) (2^k*M*M') := by
  have h₁ := (below_succ.mp (below_apply oU (smooth_fderiv oU h) hU hb (below_succ.mp hM).2)).2
  have h₂ := (below_succ.mp (below_apply oU ha hU hb hM')).2
  have h₃ := Below.bilin oU hU (ContinuousLinearMap.compL ℝ W W V)
    (smooth_fderiv oU (smooth_apply oU (smooth_fderiv oU h) b))
    (smooth_fderiv oU (smooth_apply oU ha b)) h₁ h₂
  intro j hj x hx
  refine (h₃ j hj x hx).trans ?_
  have M0 := hM.nonneg hx
  have M0' := hM'.nonneg hx
  have n₃ := ContinuousLinearMap.norm_compL_le ℝ W W V
  calc _ ≤ 1*2^k*M*M' := by gcongr
    _ = _ := by ring

/-- The commutator of the operator with the derivative. -/
theorem lapl_fderiv {a : W → W →L[ℝ] W} {u : W → V} (ha : ContDiffOn ℝ ∞ a U)
    (h : ContDiffOn ℝ ∞ u U) {x : W} (hx : x ∈ U) :
    lapl a (fderiv ℝ u) x = fderiv ℝ (lapl a u) x -
      ∑ i, mix a u (stdOrthonormalBasis ℝ W i) x := by
  set b := stdOrthonormalBasis ℝ W
  have d : HasFDerivAt (hess u) (fderiv ℝ (hess u) x) x :=
    ((smooth_at oU (smooth_hess oU h) hx 1).differentiableAt (by simp)).hasFDerivAt
  have d' : HasFDerivAt a (fderiv ℝ a x) x :=
    ((smooth_at oU ha hx 1).differentiableAt (by simp)).hasFDerivAt
  have d'' : HasFDerivAt (fderiv ℝ u) (hess u x) x :=
    ((smooth_at oU (smooth_fderiv oU h) hx 1).differentiableAt (by simp)).hasFDerivAt
  have each : ∀ i, HasFDerivAt (fun y => hess u y (a y (b i)) (b i))
      ((ContinuousLinearMap.apply ℝ V (b i)).comp ((hess u x).comp
        ((ContinuousLinearMap.apply ℝ W (b i)).comp (fderiv ℝ a x)) +
          (fderiv ℝ (hess u) x).flip (a x (b i)))) x := fun i =>
    (ContinuousLinearMap.apply ℝ V (b i)).hasFDerivAt.comp x
      (d.clm_apply ((ContinuousLinearMap.apply ℝ W (b i)).hasFDerivAt.comp x d'))
  have s : HasFDerivAt (lapl a u) (∑ i, (ContinuousLinearMap.apply ℝ V (b i)).comp
      ((hess u x).comp ((ContinuousLinearMap.apply ℝ W (b i)).comp (fderiv ℝ a x)) +
          (fderiv ℝ (hess u) x).flip (a x (b i)))) x := by
    have := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => each i
    exact this
  have m : ∀ i, mix a u (b i) x = ((ContinuousLinearMap.apply ℝ V (b i)).comp (hess u x)).comp
      ((ContinuousLinearMap.apply ℝ W (b i)).comp (fderiv ℝ a x)) := fun i => by
    have h₁ : HasFDerivAt (fun y => fderiv ℝ u y (b i))
        ((ContinuousLinearMap.apply ℝ V (b i)).comp (hess u x)) x :=
      (ContinuousLinearMap.apply ℝ V (b i)).hasFDerivAt.comp x d''
    have h₂ : HasFDerivAt (fun y => a y (b i))
        ((ContinuousLinearMap.apply ℝ W (b i)).comp (fderiv ℝ a x)) x :=
      (ContinuousLinearMap.apply ℝ W (b i)).hasFDerivAt.comp x d'
    rw [mix,h₁.fderiv,h₂.fderiv]
  rw [s.fderiv,← Finset.sum_sub_distrib]
  change ∑ i, hess (fderiv ℝ u) x (a x (b i)) (b i) = _
  refine Finset.sum_congr rfl fun i _ => ContinuousLinearMap.ext fun w => ?_
  rw [m]
  change _ = (hess u x (fderiv ℝ a x w (b i)) (b i) + fderiv ℝ (hess u) x w (a x (b i)) (b i)) -
    hess u x (fderiv ℝ a x w (b i)) (b i)
  rw [add_sub_cancel_left,third_symm oU h hx]

theorem smooth_lapl {a : W → W →L[ℝ] W} {u : W → V} (ha : ContDiffOn ℝ ∞ a U)
    (h : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (lapl a u) U := by
  have h₁ : ∀ i, ContDiffOn ℝ ∞ (fun x => hess u x (a x (stdOrthonormalBasis ℝ W i))
      (stdOrthonormalBasis ℝ W i)) U := fun i =>
    ((smooth_hess oU h).clm_apply (ha.clm_apply contDiffOn_const)).clm_apply contDiffOn_const
  have h₂ := ContDiffOn.sum (s := Finset.univ) fun i _ => h₁ i
  exact h₂
end Commute

/-- Coefficients close to the identity with a given Lipschitz constant. -/
structure Mild (a : W → W →L[ℝ] W) (B : Set W) (Λ : ℝ) : Prop where
  symm : ∀ x ∈ B, ∀ v w, ⟪a x v,w⟫ = ⟪v,a x w⟫
  low : ∀ x ∈ B, ∀ v, 3/4*‖v‖^2 ≤ ⟪a x v,v⟫
  up : ∀ x ∈ B, ∀ v, ⟪a x v,v⟫ ≤ 5/4*‖v‖^2
  lip : ∀ x ∈ B, ∀ y ∈ B, ∀ v, ⟪a y v-a x v,v⟫ ≤ Λ*‖x-y‖*‖v‖^2
  nonneg : 0 ≤ Λ

theorem Mild.calm {a : W → W →L[ℝ] W} {B : Set W} {Λ r : ℝ} {c : W} (h : Mild a B Λ)
    (sub : closedBall c r ⊆ B) (small : 6*Λ*finrank ℝ W*r ≤ 1) : Calm a c r Λ where
  symm x hx := h.symm x (sub hx)
  low x hx := h.low x (sub hx)
  up x hx := h.up x (sub hx)
  lip x hx y hy := h.lip x (sub hx) y (sub hy)
  nonneg := h.nonneg
  small := small

/-- The interior estimate of order `k+1`. -/
theorem interior {U A B : Set W} (oU : IsOpen U) (BU : B ⊆ U) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (AB : ∀ x ∈ A, closedBall x r₀ ⊆ B) {a : W → W →L[ℝ] W} {Λ : ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (m : Mild a B Λ) (bd : ∀ k, ∃ M, 0 ≤ M ∧ Below k B a M) (k : ℕ) : ∀ ε > 0, ∃ C, 0 ≤ C ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (u : W → V), ContDiffOn ℝ ∞ u U →
        ∀ M F s, Below (k+1) B u M → Below k B (lapl a u) F → Below k B u s →
          Below (k+1) A u (ε*(F+M)+C*s) := by
  have AB' : A ⊆ B := fun x hx => AB x hx (mem_closedBall_self hr₀.le)
  induction k with
  | zero =>
    intro ε hε
    set N : ℝ := (finrank ℝ W : ℝ)
    set r := min r₀ (min (ε/4) (1/(6*Λ*N+1)))
    have L0 := m.nonneg
    have N0 : 0 ≤ N := Nat.cast_nonneg _
    have pr : 0 < r := by positivity
    have r₁ : r ≤ r₀ := min_le_left _ _
    have r₂ : r ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
    have r₃ : r ≤ 1/(6*Λ*N+1) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨1+(80*N+8)/r,by positivity,fun V _ _ u hu M F s hM hF hs => ?_⟩
    rw [zero_add,← zero_add 1,below_succ,below_zero]
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      have h₁ := hs.point (AB' hx)
      have h₂ : 0 ≤ ε*(F+M) := by positivity
      have h₃ : 0 ≤ (80*N+8)/r*s := by positivity
      linarith
    · have sub : closedBall x r ⊆ B := (closedBall_subset_closedBall r₁).trans (AB x hx)
      have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      have small : 6*Λ*finrank ℝ W*r ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at r₃
        change 6*Λ*N*r ≤ 1
        nlinarith
      have g := gradient (m.calm sub small) pr
        (fun y hy => smooth_at oU hu (BU (sub (ball_subset_closedBall hy))) 2)
        (hu.continuousOn.mono (sub.trans BU)) (fun y hy => hs.point (sub hy))
        (fun y hy => hF.point (sub (ball_subset_closedBall hy)))
      refine g.trans ?_
      have h₁ : 4*r*F ≤ ε*F := mul_le_mul_of_nonneg_right (by linarith) F0
      have h₂ : (80*N+8)*s/r = (80*N+8)/r*s := by ring
      have h₃ : 0 ≤ ε*M := by positivity
      change 4*r*F+(80*N+8)*s/r ≤ _
      rw [h₂]; linarith
  | succ k ih =>
    intro ε hε
    obtain ⟨Ma,Ma0,hMa⟩ := bd (k+1)
    set N : ℝ := (finrank ℝ W : ℝ)
    have N0 : 0 ≤ N := Nat.cast_nonneg _
    set E := N*(2^k*Ma) with hE
    have E0 : 0 ≤ E := by positivity
    obtain ⟨C,C0,hC⟩ := ih (ε/(1+E)) (by positivity)
    refine ⟨1+C,by positivity,fun V _ _ u hu M F s hM hF hs => ?_⟩
    rw [below_succ]
    have e₀ : ε/(1+E) ≤ ε := div_le_self hε.le (by linarith)
    refine ⟨fun x hx => ?_,?_⟩
    · have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      have h₁ := hs.point (AB' hx)
      have h₂ : 0 ≤ ε*(F+M) := by positivity
      have h₃ : 0 ≤ C*s := by positivity
      linarith
    · have hM' := (below_succ.mp hM).2
      have hs' := (below_succ.mp hs).2
      have hF' := (below_succ.mp hF).2
      have hu' := smooth_fderiv oU hu
      have eq : Below k B (lapl a (fderiv ℝ u)) (F+E*M) := by
        have h₃ : Below k B (fun x => ∑ i, mix a u (stdOrthonormalBasis ℝ W i) x)
            (∑ i : Fin (finrank ℝ W), 2^k*M*Ma) :=
          Below.sum oU BU _ (fun i _ => smooth_mix oU ha hu _)
            fun i _ => below_mix oU ha hu BU ((stdOrthonormalBasis ℝ W).norm_eq_one i).le hM hMa
        have h₄ := (hF'.sub oU BU (smooth_fderiv oU (smooth_lapl oU ha hu))
          (ContDiffOn.sum fun i _ => smooth_mix oU ha hu _) h₃).congr oU BU
            (g := lapl a (fderiv ℝ u)) fun x hx => lapl_fderiv oU ha hu hx
        intro j hj x hx
        refine (h₄ j hj x hx).trans ?_
        have M0 := hM.nonneg hx
        have : ∑ i : Fin (finrank ℝ W), 2^k*M*Ma = E*M := by
          simp [hE]; ring
        linarith
      intro j hj x hx
      have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      refine (hC (W →L[ℝ] V) (fderiv ℝ u) hu' M (F+E*M) s hM' eq hs' j hj x hx).trans ?_
      have h₁ : ε/(1+E)*(F+E*M+M) ≤ ε*(F+M) := by
        have : ε/(1+E)*(F+E*M+M) = ε/(1+E)*F+ε*M := by field_simp; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right e₀ F0
        linarith
      linarith

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
