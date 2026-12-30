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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

/-! §4.1. The volume density of a metric and the divergence of a one-form
under a change of coordinates. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (W) in
/-- The trace of an operator. -/
def trL : (W →L[ℝ] W) →L[ℝ] ℝ :=
  ∑ k, ((innerSL ℝ (stdOrthonormalBasis ℝ W k)).comp
    (ContinuousLinearMap.apply ℝ W (stdOrthonormalBasis ℝ W k)))

theorem trL_apply (T : W →L[ℝ] W) :
    trL W T = ∑ k, ⟪stdOrthonormalBasis ℝ W k,T (stdOrthonormalBasis ℝ W k)⟫ := by
  rw [trL,sum_apply]; rfl

theorem trL_eq (T : W →L[ℝ] W) : trL W T = LinearMap.trace ℝ W T.toLinearMap := by
  rw [trL_apply,LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ W)]; rfl

theorem trL_comm (S T : W →L[ℝ] W) : trL W (S*T) = trL W (T*S) := by
  rw [trL_eq,trL_eq]; exact LinearMap.trace_mul_comm ℝ S.toLinearMap T.toLinearMap

theorem trL_rank (f : W →L[ℝ] ℝ) (w : W) : trL W (f.smulRight w) = f w := by
  rw [trL_apply]
  have h := congrArg f ((stdOrthonormalBasis ℝ W).sum_repr' w)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
  rw [ContinuousLinearMap.smulRight_apply,inner_smul_right,map_smul,smul_eq_mul,mul_comm]

theorem det_mul' (S T : W →L[ℝ] W) : (S*T).det = S.det*T.det :=
  LinearMap.det_comp S.toLinearMap T.toLinearMap

theorem det_one' : (1 : W →L[ℝ] W).det = 1 := LinearMap.det_id

theorem det_smooth : ContDiff ℝ ∞ fun T : W →L[ℝ] W => T.det := by
  let b := stdOrthonormalBasis ℝ W
  have e : (fun T : W →L[ℝ] W => T.det) = fun T => ∑ σ : Equiv.Perm (Fin (finrank ℝ W)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ)*∏ i, ⟪b (σ i),T (b i)⟫ := by
    funext T
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix b.toBasis,Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [LinearMap.toMatrix_apply,b.coe_toBasis,b.coe_toBasis_repr_apply,b.repr_apply_apply]; rfl
  rw [e]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact ((innerSL ℝ (b (σ i))).comp (ContinuousLinearMap.apply ℝ W (b i))).contDiff

theorem det_near : HasFDerivAt (fun T : W →L[ℝ] W => T.det) (trL W) 1 := by
  have d := (det_smooth (W := W)).differentiable (by simp) 1
  have h := d.hasFDerivAt
  convert h using 1
  ext M
  let b := stdOrthonormalBasis ℝ W
  have l : HasDerivAt (fun t : ℝ => (1 : W →L[ℝ] W)+t • M) M 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const M).const_add 1
  have h' : HasFDerivAt (fun T : W →L[ℝ] W => T.det)
      (fderiv ℝ (fun T : W →L[ℝ] W => T.det) 1) ((1 : W →L[ℝ] W)+(0 : ℝ) • M) := by
    rw [zero_smul,add_zero]; exact h
  have c := h'.comp_hasDerivAt (0 : ℝ) l
  set A := LinearMap.toMatrix b.toBasis b.toBasis M.toLinearMap with hA
  set q : Polynomial ℝ := (1+(Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det.divX.divX with hq
  have e : ((fun T : W →L[ℝ] W => T.det) ∘ fun t : ℝ => (1 : W →L[ℝ] W)+t • M) =
      fun t => 1+A.trace*t+q.eval t*t^2 := by
    funext t
    rw [← Matrix.det_one_add_smul,Function.comp_apply,ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix b.toBasis]
    congr 1
    rw [hA,← LinearMap.toMatrix_one b.toBasis]
    change LinearMap.toMatrix b.toBasis b.toBasis (1+t • M.toLinearMap) = _
    rw [map_add,map_smul]
  rw [e] at c
  have p : HasDerivAt (fun t : ℝ => 1+A.trace*t+q.eval t*t^2) A.trace 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => 1+A.trace*t) (A.trace*1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul A.trace).const_add 1
    have h₂ : HasDerivAt (fun t : ℝ => t^2) (2*(0 : ℝ)^(2-1)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h₃ := h₁.fun_add ((Polynomial.hasDerivAt q 0).fun_mul h₂)
    convert h₃ using 1
    simp
  exact ((trL_eq M).trans (LinearMap.trace_eq_matrix_trace ℝ b.toBasis M.toLinearMap)).trans
    (c.unique p).symm

theorem inv_comm {S R : W →L[ℝ] W} (h : S*R = 1) : R*S = 1 := by
  have h' : S.toLinearMap*R.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap h
  exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.mp h')

/-- The derivative of the determinant at an invertible operator. -/
theorem det_deriv {S R : W →L[ℝ] W} (h : S*R = 1) :
    HasFDerivAt (fun T : W →L[ℝ] W => T.det)
      (S.det • (trL W).comp (ContinuousLinearMap.mul ℝ (W →L[ℝ] W) R)) S := by
  have h' : R*S = 1 := inv_comm h
  have d : HasFDerivAt (fun T : W →L[ℝ] W => T.det) (trL W) (R*S) := by rw [h']; exact det_near
  have m : HasFDerivAt (fun T : W →L[ℝ] W => R*T) (ContinuousLinearMap.mul ℝ (W →L[ℝ] W) R) S :=
    (ContinuousLinearMap.mul ℝ (W →L[ℝ] W) R).hasFDerivAt
  have c := (d.comp S m).const_mul S.det
  refine c.congr_of_eventuallyEq (Eventually.of_forall fun T => ?_)
  change T.det = S.det*(R*T).det
  rw [← det_mul',← mul_assoc,h,one_mul]

theorem det_ne {S R : W →L[ℝ] W} (h : S*R = 1) : S.det ≠ 0 := fun z => by
  have := congrArg ContinuousLinearMap.det h
  rw [det_mul',det_one',z,zero_mul] at this
  exact zero_ne_one this

/-- The derivative of the absolute value of the determinant. -/
theorem abs_det_deriv {S R : W →L[ℝ] W} (h : S*R = 1) :
    HasFDerivAt (fun T : W →L[ℝ] W => |T.det|)
      (|S.det| • (trL W).comp (ContinuousLinearMap.mul ℝ (W →L[ℝ] W) R)) S := by
  have d := det_deriv h
  rcases lt_or_gt_of_ne (det_ne h) with n | p
  · have e : (fun T : W →L[ℝ] W => |T.det|) =ᶠ[𝓝 S] fun T => -T.det := by
      filter_upwards [d.continuousAt.eventually (gt_mem_nhds n)] with T hT using abs_of_neg hT
    rw [abs_of_neg n]
    exact (d.neg.congr_of_eventuallyEq e).congr_fderiv (neg_smul _ _).symm
  · have e : (fun T : W →L[ℝ] W => |T.det|) =ᶠ[𝓝 S] fun T => T.det := by
      filter_upwards [d.continuousAt.eventually (lt_mem_nhds p)] with T hT using abs_of_pos hT
    rw [abs_of_pos p]
    exact d.congr_of_eventuallyEq e

/-- The divergence of a vector density under a change of coordinates. -/
theorem piola {ψ V Z : W → W} {x : W} (hψ : ContDiffAt ℝ 2 ψ x) {R : W →L[ℝ] W}
    (hR : fderiv ℝ ψ x*R = 1) (hV : DifferentiableAt ℝ V (ψ x)) (hZ : DifferentiableAt ℝ Z x)
    (e : ∀ᶠ z in 𝓝 x, fderiv ℝ ψ z (Z z) = |(fderiv ℝ ψ z).det| • V (ψ z)) :
    trL W (fderiv ℝ Z x) = |(fderiv ℝ ψ x).det| * trL W (fderiv ℝ V (ψ x)) := by
  set S := fderiv ℝ ψ x with hS
  have hR' : R*S = 1 := inv_comm hR
  have dψ : HasFDerivAt ψ S x := (hψ.differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ ψ) (hess ψ x) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have l := d2.clm_apply hZ.hasFDerivAt
  have j := (abs_det_deriv hR).comp x d2
  have r := j.smul (hV.hasFDerivAt.comp x dψ)
  have u := (l.congr_of_eventuallyEq (EventuallyEq.symm e)).unique r
  -- the value at the point
  have v : |S.det| • R (V (ψ x)) = Z x := by
    rw [← map_smul,← e.self_of_nhds]
    exact congrArg (fun T : W →L[ℝ] W => T (Z x)) hR'
  -- the second derivative as an operator
  have key : ∀ w, fderiv ℝ Z x w = -(R (hess ψ x w (Z x)))+trL W (R*hess ψ x w) • Z x+
      |S.det| • R (fderiv ℝ V (ψ x) (S w)) := by
    intro w
    have h := congrArg (fun T : W →L[ℝ] W => R (T w)) u
    change R (S (fderiv ℝ Z x w)+hess ψ x w (Z x)) = R (|S.det| • fderiv ℝ V (ψ x) (S w)+
      (|S.det| • trL W (R*hess ψ x w)) • V (ψ x)) at h
    rw [map_add,map_add] at h
    have i : R (S (fderiv ℝ Z x w)) = fderiv ℝ Z x w :=
      congrArg (fun T : W →L[ℝ] W => T (fderiv ℝ Z x w)) hR'
    have t : (|S.det| • trL W (R*hess ψ x w)) • R (V (ψ x)) = trL W (R*hess ψ x w) • Z x := by
      rw [← v,smul_smul,smul_eq_mul,mul_comm]
    rw [i,map_smul,map_smul,t] at h
    rw [eq_sub_of_add_eq h]
    module
  let T₁ : W →L[ℝ] W := R*hess ψ x (Z x)
  let f : W →L[ℝ] ℝ := (trL W).comp ((ContinuousLinearMap.mul ℝ (W →L[ℝ] W) R).comp (hess ψ x))
  have op : fderiv ℝ Z x = -T₁+f.smulRight (Z x)+|S.det| • (R*(fderiv ℝ V (ψ x)*S)) := by
    ext w
    rw [key]
    change _ = -(R (hess ψ x (Z x) w))+trL W (R*hess ψ x w) • Z x+
      |S.det| • R (fderiv ℝ V (ψ x) (S w))
    rw [hess_symm hψ w (Z x)]
  rw [op,map_add,map_add,map_neg,trL_rank,map_smul,
    trL_comm R (fderiv ℝ V (ψ x)*S),mul_assoc,hR,mul_one,smul_eq_mul]
  change -(trL W (R*hess ψ x (Z x)))+trL W (R*hess ψ x (Z x))+_ = _
  rw [neg_add_cancel,zero_add]

theorem det_adj (S : W →L[ℝ] W) : (ContinuousLinearMap.adjoint S).det = S.det := by
  let b := stdOrthonormalBasis ℝ W
  have e : LinearMap.toMatrix b.toBasis b.toBasis (ContinuousLinearMap.adjoint S).toLinearMap =
      (LinearMap.toMatrix b.toBasis b.toBasis S.toLinearMap).transpose := by
    ext i j
    rw [Matrix.transpose_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,b.coe_toBasis,
      b.coe_toBasis_repr_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply,b.repr_apply_apply]
    change ⟪b i,ContinuousLinearMap.adjoint S (b j)⟫ = ⟪b j,S (b i)⟫
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  rw [ContinuousLinearMap.det,ContinuousLinearMap.det,← LinearMap.det_toMatrix b.toBasis,e,
    Matrix.det_transpose,LinearMap.det_toMatrix]

/-- The volume density of the metric with inverse `A`. -/
def dens (A : W →L[ℝ] W) : ℝ := (√|A.det|)⁻¹

theorem dens_pos {A : W →L[ℝ] W} (h : A.det ≠ 0) : 0 < dens A :=
  inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr h))

theorem dens_one : dens (1 : W →L[ℝ] W) = 1 := by
  rw [dens,det_one',abs_one,Real.sqrt_one,inv_one]

theorem dens_smooth {A : W →L[ℝ] W} (h : A.det ≠ 0) : ContDiffAt ℝ ∞ (dens (W := W)) A := by
  have d : ContDiffAt ℝ ∞ (fun T : W →L[ℝ] W => |T.det|) A :=
    (contDiffAt_abs h).comp A det_smooth.contDiffAt
  exact (d.sqrt (abs_ne_zero.mpr h)).inv (Real.sqrt_pos.mpr (abs_pos.mpr h)).ne'

theorem dens_change {A b S : W →L[ℝ] W} (hS : S.det ≠ 0)
    (e : b = S*(A*ContinuousLinearMap.adjoint S)) : dens A = |S.det| * dens b := by
  have h : √|b.det| = |S.det| * √|A.det| := by
    have : |b.det| = |S.det|^2*|A.det| := by
      rw [e,det_mul',det_mul',det_adj,abs_mul,abs_mul]; ring
    rw [this,Real.sqrt_mul (by positivity),Real.sqrt_sq (abs_nonneg _)]
  have p := abs_pos.mpr hS
  rw [dens,dens,h,mul_inv,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]

variable (W) in
/-- The vector dual to a functional. -/
def sharp : (W →L[ℝ] ℝ) →L[ℝ] W :=
  ∑ k, (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ W k)).smulRight
    (stdOrthonormalBasis ℝ W k)

theorem sharp_inner (y : W →L[ℝ] ℝ) (v : W) : ⟪sharp W y,v⟫ = y v := by
  have h := congrArg y ((stdOrthonormalBasis ℝ W).sum_repr' v)
  rw [map_sum] at h
  rw [sharp,sum_apply,sum_inner]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
  rw [ContinuousLinearMap.smulRight_apply,real_inner_smul_left,map_smul,smul_eq_mul,mul_comm]; rfl

theorem sharp_comp (y : W →L[ℝ] ℝ) (S : W →L[ℝ] W) :
    sharp W (y.comp S) = ContinuousLinearMap.adjoint S (sharp W y) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [sharp_inner,ContinuousLinearMap.adjoint_inner_left,sharp_inner]; rfl

/-- The vector density of a one-form. -/
def current (A : W →L[ℝ] W) (y : W →L[ℝ] ℝ) : W := dens A • A (sharp W y)

theorem current_change {A b S : W →L[ℝ] W} (hS : S.det ≠ 0)
    (e : b = S*(A*ContinuousLinearMap.adjoint S)) (y : W →L[ℝ] ℝ) :
    S (current A (y.comp S)) = |S.det| • current b y := by
  rw [current,current,map_smul,sharp_comp,dens_change hS e,smul_smul,e]; rfl

/-- The divergence of a one-form, computed in coordinates in which the
metric is constant up to second order. -/
theorem current_div {ψ : W → W} {A b : W → W →L[ℝ] W} {y Y : W → W →L[ℝ] ℝ} {x : W}
    (hψ : ContDiffAt ℝ 2 ψ x) {R : W →L[ℝ] W} (hR : fderiv ℝ ψ x*R = 1)
    (ha : ∀ᶠ z in 𝓝 x, b (ψ z) = fderiv ℝ ψ z*(A z*ContinuousLinearMap.adjoint (fderiv ℝ ψ z)))
    (hy : ∀ᶠ z in 𝓝 x, y z = (Y (ψ z)).comp (fderiv ℝ ψ z)) (b1 : b (ψ x) = 1)
    (b2 : HasFDerivAt b (0 : W →L[ℝ] W →L[ℝ] W) (ψ x)) (hY : DifferentiableAt ℝ Y (ψ x))
    (dZ : DifferentiableAt ℝ (fun z => current (A z) (y z)) x) :
    trL W (fderiv ℝ (fun z => current (A z) (y z)) x) = dens (A x)*∑ k,
      fderiv ℝ Y (ψ x) (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W k) := by
  have S0 := det_ne hR
  have cS : ContinuousAt (fun z => (fderiv ℝ ψ z).det) x :=
    (det_smooth.continuous.continuousAt).comp
      (hψ.fderiv_right (m := 1) (by norm_num)).continuousAt
  have eS := cS.eventually_ne S0
  have d1 : HasFDerivAt (fun w => dens (b w)) (0 : W →L[ℝ] ℝ) (ψ x) := by
    have h : DifferentiableAt ℝ (dens (W := W)) (b (ψ x)) :=
      (dens_smooth (by rw [b1,det_one']; exact one_ne_zero)).differentiableAt (by simp)
    exact (h.hasFDerivAt.comp (ψ x) b2).congr_fderiv (ContinuousLinearMap.comp_zero _)
  have dV : HasFDerivAt (fun w => current (b w) (Y w)) ((sharp W).comp (fderiv ℝ Y (ψ x)))
      (ψ x) := by
    have h₁ : HasFDerivAt (fun w => sharp W (Y w)) ((sharp W).comp (fderiv ℝ Y (ψ x))) (ψ x) :=
      (sharp W).hasFDerivAt.comp (ψ x) hY.hasFDerivAt
    refine (d1.fun_smul (b2.clm_apply h₁)).congr_fderiv ?_
    rw [b1,dens_one]
    ext v
    simp
  have p := piola (V := fun w => current (b w) (Y w)) hψ hR dV.differentiableAt dZ (by
    filter_upwards [ha,hy,eS] with z h₁ h₂ h₃
    rw [h₂]
    exact current_change h₃ h₁ (Y (ψ z)))
  rw [p,dV.fderiv,dens_change S0 ha.self_of_nhds,b1,dens_one,mul_one,trL_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm]
  exact sharp_inner _ _

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
