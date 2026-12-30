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

public import LeanK6.Rigidity.HarmonicForms.Corlette
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false

/-! §4.1. Equivariant linear maps between representations with harmonic
metrics are parallel. This contains the uniqueness of the connection of a
harmonic metric. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

section Constant
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative at a point of a chart, from the derivative at the centre
of another chart. -/
theorem deriv_zero {u : X → V} (hu : K.Smooth u)
    (h : ∀ p, fderiv ℝ (fun x => u (K.c p x)) 0 = 0) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) : fderiv ℝ (fun x => u (K.c p x)) x = 0 := by
  have h0 := centre_mem (K := K) (K.c p x)
  obtain ⟨φ,N,oN,xN,-,φx,sφ,mφ,eq,-⟩ := K.change (K.c p x) p 1 0 h0 x hx (by
    rw [K.centre,one_smul])
  have e : (fun z => u (K.c p z)) =ᶠ[𝓝 x] (fun z => u (K.c (K.c p x) z)) ∘ φ := by
    filter_upwards [oN.mem_nhds xN] with z hz
    rw [eq z hz,one_smul]; rfl
  have d₁ : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (((sφ.contDiffAt (oN.mem_nhds xN)).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (fun z => u (K.c (K.c p x) z)) (0 : K.E →L[ℝ] V) (φ x) := by
    rw [φx,← h (K.c p x)]
    exact ((hu.at _ h0).differentiableAt (by simp)).hasFDerivAt
  rw [e.fderiv_eq,(d₂.comp x d₁).fderiv]
  exact ContinuousLinearMap.zero_comp _

/-- A function with vanishing derivatives is constant. -/
theorem constant {u : X → V} (hu : K.Smooth u)
    (h : ∀ p, fderiv ℝ (fun x => u (K.c p x)) 0 = 0) (p q : X) : u p = u q := by
  let _ := K.top
  have := K.conn
  have near : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), u (K.c p x) = u p := fun p x hx => by
    have := (convex_ball (0 : K.E) (K.r p)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x => u (K.c p x)) (C := 0)
      (fun z hz => (hu.at p hz).differentiableAt (by simp))
      (fun z hz => by rw [deriv_zero hu h p hz,norm_zero]) (centre_mem p) hx
    rw [zero_mul] at this
    have e := sub_eq_zero.mp (norm_le_zero_iff.mp this)
    rwa [K.centre] at e
  have loc : IsLocallyConstant u := (IsLocallyConstant.iff_eventually_eq u).mpr fun p => by
    have o := K.image p _ subset_rfl isOpen_ball
    have m : p ∈ K.c p '' ball 0 (K.r p) := ⟨0,centre_mem p,K.centre p⟩
    filter_upwards [o.mem_nhds m] with q hq
    obtain ⟨x,hx,rfl⟩ := hq
    exact near p x hx
  exact loc.apply_eq_of_preconnectedSpace p q
end Constant

open Form

section Two
variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {J₁ : E₁ →L[ℝ] E₁} {J₂ : E₂ →L[ℝ] E₂} {P₁ : Pair Γ J₁} {P₂ : Pair Γ J₂}
  (M₁ : K.Metric P₁) (M₂ : K.Metric P₂) (T : E₁ →L[ℝ] E₂)

/-- The adjoint of a map with respect to two metrics. -/
def adj (p : X) : E₂ →L[ℝ] E₁ :=
  (op (inv (M₁.H p))).comp ((ContinuousLinearMap.adjoint T).comp (op (M₂.H p)))

theorem adj_smooth : K.Smooth (adj M₁ M₂ T) := fun p => by
  have h₁ : ContDiffOn ℝ ∞ (fun x => op (inv (M₁.H (K.c p x)))) (ball 0 (K.r p)) :=
    root_smooth isOpen_ball (M₁.smooth p) fun _ _ => M₁.pos _
  have h₂ : ContDiffOn ℝ ∞ (fun x => op (M₂.H (K.c p x))) (ball 0 (K.r p)) :=
    op_smooth.comp_contDiffOn (M₂.smooth p)
  exact h₁.clm_comp (contDiffOn_const.clm_comp h₂)

/-- The adjoint identity for the inner products determined by the two metrics. -/
theorem adj_inner (p : X) (v : E₂) (w : E₁) :
    ⟪op (M₁.H p) (adj M₁ M₂ T p v),w⟫ = ⟪op (M₂.H p) v,T w⟫ := by
  change ⟪op (M₁.H p) (op (inv (M₁.H p)) (ContinuousLinearMap.adjoint T (op (M₂.H p) v))),w⟫ = _
  rw [Pos.right (M₁.pos p),ContinuousLinearMap.adjoint_inner_left]

variable {T} (hT : ∀ g v, T (P₁.ρ g v) = P₂.ρ g (T v))

theorem Metric.form_move {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P) (g : Γ) (p : X)
    (v w : E) : ⟪op (M.H (g • p)) (P.ρ g v),P.ρ g w⟫ = ⟪op (M.H p) v,w⟫ := by
  rw [M.equiv,P.twist_form,Net.rep_inv (ρ := P.ρ),Net.rep_inv (ρ := P.ρ)]

/-- Vectors are determined by their products for a metric. -/
theorem form_ext {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : E →L[ℝ] E} {G : Form J} (hG : G ∈ Pos J) {v v' : E}
    (h : ∀ w, ⟪op G v,w⟫ = ⟪op G v',w⟫) : v = v' := by
  have := ext_inner_right ℝ h
  rw [← Pos.left hG v,this,Pos.left hG]

include hT in
theorem adj_move (g : Γ) (p : X) (v : E₂) :
    adj M₁ M₂ T (g • p) (P₂.ρ g v) = P₁.ρ g (adj M₁ M₂ T p v) := by
  refine form_ext (M₁.pos (g • p)) fun w => ?_
  have e : w = P₁.ρ g (P₁.ρ g⁻¹ w) := (Net.rep_inv' (ρ := P₁.ρ) g w).symm
  rw [adj_inner,e,hT,M₂.form_move,M₁.form_move,adj_inner]

/-- The failure of a map to be parallel. -/
def defect (T : E₁ →L[ℝ] E₂) (p : X) (x : K.E) : K.E →L[ℝ] (E₁ →L[ℝ] E₂) :=
  (((ContinuousLinearMap.compL ℝ E₁ E₂ E₂).flip T).comp (M₂.conn.val p x))-
    ((ContinuousLinearMap.compL ℝ E₁ E₁ E₂ T).comp (M₁.conn.val p x))

theorem defect_apply (T : E₁ →L[ℝ] E₂) (p : X) (x w : K.E) (v : E₁) :
    defect M₁ M₂ T p x w v = M₂.conn.val p x w (T v)-T (M₁.conn.val p x w v) := rfl

theorem defect_smooth (T : E₁ →L[ℝ] E₂) (p : X) :
    ContDiffOn ℝ ∞ (defect M₁ M₂ T p) (ball 0 (K.r p)) :=
  (contDiffOn_const.clm_comp (M₂.conn.smooth p)).sub (contDiffOn_const.clm_comp (M₁.conn.smooth p))

/-- The derivative of the adjoint. -/
theorem adj_deriv (T : E₁ →L[ℝ] E₂) (p : X) (w : K.E) :
    fderiv ℝ (fun x => adj M₁ M₂ T (K.c p x)) 0 w =
      (adj M₁ M₂ T p).comp (M₂.conn.val p 0 w)-(M₁.conn.val p 0 w).comp (adj M₁ M₂ T p) := by
  have h0 := centre_mem (K := K) p
  have s₁ : ContDiffOn ℝ ∞ (fun x => op (inv (M₁.H (K.c p x)))) (ball 0 (K.r p)) :=
    root_smooth isOpen_ball (M₁.smooth p) fun _ _ => M₁.pos _
  have d₁ : HasFDerivAt (fun x => op (inv (M₁.H (K.c p x)))) _ 0 :=
    ((s₁.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (fun x => op (M₂.H (K.c p x)))
      ((op (J := J₂)).comp (fderiv ℝ (M₂.chart p) 0)) 0 :=
    (op (J := J₂)).hasFDerivAt.comp (0 : K.E) ((M₂.smooth.at p h0).differentiableAt
      (by simp)).hasFDerivAt
  have d := d₁.clm_comp ((hasFDerivAt_const (ContinuousLinearMap.adjoint T) (0 : K.E)).clm_comp d₂)
  have r := root_deriv (h := M₁.chart p) isOpen_ball (M₁.smooth p) (fun _ _ => M₁.pos _) h0 w
  have e₂ : op (M₂.chart p 0)*M₂.conn.val p 0 w = op (fderiv ℝ (M₂.chart p) 0 w) := by
    change op (M₂.chart p 0)*(op (inv (M₂.chart p 0))*op (fderiv ℝ (M₂.chart p) 0 w)) = _
    exact ContinuousLinearMap.ext fun v => Pos.right (M₂.pos _) _
  have c₁ : M₁.H p = M₁.chart p 0 := (congrArg M₁.H (K.centre p)).symm
  have c₂ : M₂.H p = M₂.chart p 0 := (congrArg M₂.H (K.centre p)).symm
  change fderiv ℝ (fun x => (op (inv (M₁.H (K.c p x)))).comp
    ((ContinuousLinearMap.adjoint T).comp (op (M₂.H (K.c p x))))) 0 w = _
  rw [d.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change op (inv (M₁.chart p 0)) (ContinuousLinearMap.adjoint T
    (op (fderiv ℝ (M₂.chart p) 0 w) v)+0)+
      (fderiv ℝ (fun x => op (inv (M₁.chart p x))) 0 w) (ContinuousLinearMap.adjoint T
        (op (M₂.chart p 0) v)) = _
  rw [r,← e₂,add_zero,adj,c₁,c₂]
  change _+-(op (inv (M₁.chart p 0)) (op (fderiv ℝ (M₁.chart p) 0 w) (op (inv (M₁.chart p 0))
    (ContinuousLinearMap.adjoint T (op (M₂.chart p 0) v))))) = _
  rw [← sub_eq_add_neg]; rfl

include hT in
theorem defect_law (p q : X) (g : Γ) (y : K.E) (hy : y ∈ ball (0 : K.E) (K.r q))
    (φ : K.E → K.E) (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : K.E) (K.r p))
    (e : ∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) (w : K.E) (v : E₁) :
    defect M₁ M₂ T q y w (P₁.ρ g v) = P₂.ρ g (defect M₁ M₂ T p (φ y) (fderiv ℝ φ y w) v) := by
  rw [defect_apply,defect_apply,M₁.conn.law p q g y hy φ hφ hp e,M₂.conn.law p q g y hy φ hφ hp e,
    map_sub]
  change P₂.ρ g (M₂.conn.val p (φ y) (fderiv ℝ φ y w) (P₂.ρ g⁻¹ (T (P₁.ρ g v))))-
    T (P₁.ρ g (M₁.conn.val p (φ y) (fderiv ℝ φ y w) (P₁.ρ g⁻¹ (P₁.ρ g v)))) = _
  rw [hT,Net.rep_inv (ρ := P₁.ρ),Net.rep_inv (ρ := P₂.ρ),hT]

/-- The derivative of the square of an equivariant map. -/
def energy : K.OneForm := OneForm.of
  (fun p x => ((trL E₁).comp ((ContinuousLinearMap.compL ℝ E₁ E₂ E₁ (adj M₁ M₂ T (K.c p x))).comp
    (defect M₁ M₂ T p x))).toLinearMap)
  (fun p w => (trL E₁).contDiff.comp_contDiffOn ((adj_smooth M₁ M₂ T p).clm_comp
    ((defect_smooth M₁ M₂ T p).clm_apply contDiffOn_const)))
  (fun p q g y hy φ hφ hp e w => by
    change trL E₁ ((adj M₁ M₂ T (K.c q y)).comp (defect M₁ M₂ T q y w)) =
      trL E₁ ((adj M₁ M₂ T (K.c p (φ y))).comp (defect M₁ M₂ T p (φ y) (fderiv ℝ φ y w)))
    rw [← trace_conj (P := P₁) g ((adj M₁ M₂ T (K.c p (φ y))).comp _)]
    congr 1
    refine ContinuousLinearMap.ext fun v => ?_
    have v' : v = P₁.ρ g (P₁.ρ g⁻¹ v) := (Net.rep_inv' (ρ := P₁.ρ) g v).symm
    change adj M₁ M₂ T (K.c q y) (defect M₁ M₂ T q y w v) =
      P₁.ρ g (adj M₁ M₂ T (K.c p (φ y)) (defect M₁ M₂ T p (φ y) (fderiv ℝ φ y w) (P₁.ρ g⁻¹ v)))
    nth_rewrite 1 [v']
    rw [defect_law M₁ M₂ hT p q g y hy φ hφ hp e,e.self_of_nhds,adj_move M₁ M₂ hT])

/-- The divergence is the square of the defect. -/
theorem energy_div (h₁ : M₁.Flat) (h₂ : M₂.Flat) (p : X) : (energy M₁ M₂ hT).div p =
    ∑ k, trL E₁ (((adj M₁ M₂ T p).comp (M₂.conn.val p 0 (bas K.E k))-
      (M₁.conn.val p 0 (bas K.E k)).comp (adj M₁ M₂ T p)).comp
        (defect M₁ M₂ T p 0 (bas K.E k))) := by
  have h0 := centre_mem (K := K) p
  have dS : HasFDerivAt (fun x => adj M₁ M₂ T (K.c p x))
      (fderiv ℝ (fun x => adj M₁ M₂ T (K.c p x)) 0) 0 :=
    (((adj_smooth M₁ M₂ T).at p h0).differentiableAt (by simp)).hasFDerivAt
  have dW : HasFDerivAt (defect M₁ M₂ T p) (fderiv ℝ (defect M₁ M₂ T p) 0) 0 :=
    (((defect_smooth M₁ M₂ T p).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt
      (by simp)).hasFDerivAt
  have dw : ∀ k, HasFDerivAt (fun x => defect M₁ M₂ T p x (bas K.E k))
      ((ContinuousLinearMap.apply ℝ (E₁ →L[ℝ] E₂) (bas K.E k)).comp
        (fderiv ℝ (defect M₁ M₂ T p) 0)) 0 := fun k =>
    (ContinuousLinearMap.apply ℝ (E₁ →L[ℝ] E₂) (bas K.E k)).hasFDerivAt.comp (0 : K.E) dW
  have each : ∀ k, HasFDerivAt (fun x => trL E₁ ((adj M₁ M₂ T (K.c p x)).comp
      (defect M₁ M₂ T p x (bas K.E k)))) _ 0 := fun k =>
    (trL E₁).hasFDerivAt.comp (0 : K.E) (dS.clm_comp (dw k))
  refine (OneForm.of_div each).trans ?_
  have c0 : adj M₁ M₂ T (K.c p 0) = adj M₁ M₂ T p := congrArg _ (K.centre p)
  have flat : ∑ k, fderiv ℝ (defect M₁ M₂ T p) 0 (bas K.E k) (bas K.E k) = 0 := by
    have e : fderiv ℝ (defect M₁ M₂ T p) 0 =
        (ContinuousLinearMap.compL ℝ K.E _ _ ((ContinuousLinearMap.compL ℝ E₁ E₂ E₂).flip T)).comp
          (fderiv ℝ (M₂.conn.val p) 0)-
        (ContinuousLinearMap.compL ℝ K.E _ _ (ContinuousLinearMap.compL ℝ E₁ E₁ E₂ T)).comp
          (fderiv ℝ (M₁.conn.val p) 0) :=
      (((ContinuousLinearMap.compL ℝ K.E _ _ ((ContinuousLinearMap.compL ℝ E₁ E₂ E₂).flip T)
        ).hasFDerivAt.comp (0 : K.E) (M₂.conn.diff p h0).hasFDerivAt).sub
        ((ContinuousLinearMap.compL ℝ K.E _ _ (ContinuousLinearMap.compL ℝ E₁ E₁ E₂ T)
        ).hasFDerivAt.comp (0 : K.E) (M₁.conn.diff p h0).hasFDerivAt)).fderiv
    have f₁ := h₁ p
    have f₂ := h₂ p
    rw [Field.flat] at f₁ f₂
    refine ContinuousLinearMap.ext fun v => ?_
    rw [e,sum_apply]
    change ∑ k, (fderiv ℝ (M₂.conn.val p) 0 (bas K.E k) (bas K.E k) (T v)-
      T (fderiv ℝ (M₁.conn.val p) 0 (bas K.E k) (bas K.E k) v)) = 0
    rw [Finset.sum_sub_distrib,← map_sum,← sum_apply,← sum_apply,f₁,f₂,zero_apply,zero_apply,
      map_zero,sub_zero]
  have s : ∀ k, (trL E₁) ((adj M₁ M₂ T p).comp (fderiv ℝ (defect M₁ M₂ T p) 0 (bas K.E k)
      (bas K.E k))+(fderiv ℝ (fun x => adj M₁ M₂ T (K.c p x)) 0 (bas K.E k)).comp
        (defect M₁ M₂ T p 0 (bas K.E k))) = trL E₁ ((adj M₁ M₂ T p).comp
          (fderiv ℝ (defect M₁ M₂ T p) 0 (bas K.E k) (bas K.E k)))+
      trL E₁ (((adj M₁ M₂ T p).comp (M₂.conn.val p 0 (bas K.E k))-
        (M₁.conn.val p 0 (bas K.E k)).comp (adj M₁ M₂ T p)).comp
          (defect M₁ M₂ T p 0 (bas K.E k))) := fun k => by
    rw [map_add,adj_deriv]
  have t : ∑ k, trL E₁ ((adj M₁ M₂ T p).comp
      (fderiv ℝ (defect M₁ M₂ T p) 0 (bas K.E k) (bas K.E k))) = 0 := by
    have := congrArg (fun A => trL E₁ (ContinuousLinearMap.compL ℝ E₁ E₂ E₁ (adj M₁ M₂ T p) A)) flat
    beta_reduce at this
    rw [map_sum,map_sum,map_zero,map_zero] at this
    exact this
  calc _ = ∑ k, (trL E₁) ((adj M₁ M₂ T (K.c p 0)).comp (fderiv ℝ (defect M₁ M₂ T p) 0 (bas K.E k)
      (bas K.E k))+(fderiv ℝ (fun x => adj M₁ M₂ T (K.c p x)) 0 (bas K.E k)).comp
        (defect M₁ M₂ T p 0 (bas K.E k))) := rfl
    _ = _ := by rw [c0,Finset.sum_congr rfl fun k _ => s k,Finset.sum_add_distrib,t,zero_add]

/-- The square of the defect. -/
theorem defect_square (T : E₁ →L[ℝ] E₂) (p : X) (w : K.E) {ξ : Fin (finrank ℝ E₁) → E₁}
    (h : Frame (op (inv (M₁.H p))) ξ) :
    trL E₁ (((adj M₁ M₂ T p).comp (M₂.conn.val p 0 w)-
      (M₁.conn.val p 0 w).comp (adj M₁ M₂ T p)).comp (defect M₁ M₂ T p 0 w)) =
        ∑ j, ⟪op (M₂.H p) (defect M₁ M₂ T p 0 w (ξ j)),defect M₁ M₂ T p 0 w (ξ j)⟫ := by
  set W := defect M₁ M₂ T p 0 w with hW
  have c₁ : M₁.chart p 0 = M₁.H p := congrArg M₁.H (K.centre p)
  have c₂ : M₂.chart p 0 = M₂.H p := congrArg M₂.H (K.centre p)
  have s₁ := M₁.sa p 0 w
  have s₂ := M₂.sa p 0 w
  rw [c₁] at s₁
  rw [c₂] at s₂
  have e : ((adj M₁ M₂ T p).comp (M₂.conn.val p 0 w)-
      (M₁.conn.val p 0 w).comp (adj M₁ M₂ T p)).comp W =
        op (inv (M₁.H p))*((ContinuousLinearMap.adjoint W).comp ((op (M₂.H p)).comp W)) := by
    refine ContinuousLinearMap.ext fun v => form_ext (M₁.pos p) fun u => ?_
    change ⟪op (M₁.H p) (adj M₁ M₂ T p (M₂.conn.val p 0 w (W v))-
      M₁.conn.val p 0 w (adj M₁ M₂ T p (W v))),u⟫ =
        ⟪op (M₁.H p) (op (inv (M₁.H p)) (ContinuousLinearMap.adjoint W (op (M₂.H p) (W v)))),u⟫
    rw [map_sub,inner_sub_left,adj_inner,s₁,adj_inner,s₂,Pos.right (M₁.pos p),
      ContinuousLinearMap.adjoint_inner_left,← inner_sub_right]
    rfl
  rw [e,trL_comm,trace_frame h]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

include hT in
/-- Equivariant maps between harmonic metrics are parallel. -/
theorem parallel (h₁ : M₁.Flat) (h₂ : M₂.Flat) (p : X) (w : K.E) : defect M₁ M₂ T p 0 w = 0 := by
  have nn : ∀ p (w : K.E), 0 ≤ trL E₁ (((adj M₁ M₂ T p).comp (M₂.conn.val p 0 w)-
      (M₁.conn.val p 0 w).comp (adj M₁ M₂ T p)).comp (defect M₁ M₂ T p 0 w)) := fun p w => by
    obtain ⟨ξ,hξ⟩ := Pos.frame (Pos.inv_mem (M₁.pos p))
    rw [defect_square M₁ M₂ T p w hξ]
    exact Finset.sum_nonneg fun j _ => Pos.nonneg (M₂.pos p) _
  have z := (energy M₁ M₂ hT).vanish (fun p => by
    rw [energy_div M₁ M₂ hT h₁ h₂]; exact Finset.sum_nonneg fun k _ => nn p _) p
  rw [energy_div M₁ M₂ hT h₁ h₂,Finset.sum_eq_zero_iff_of_nonneg fun k _ => nn p _] at z
  have each : ∀ k, defect M₁ M₂ T p 0 (bas K.E k) = 0 := fun k => by
    obtain ⟨ξ,hξ⟩ := Pos.frame (Pos.inv_mem (M₁.pos p))
    have zk := z k (Finset.mem_univ k)
    rw [defect_square M₁ M₂ T p _ hξ,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ => Pos.nonneg (M₂.pos p) _] at zk
    refine ContinuousLinearMap.ext fun v => ?_
    have := hξ (op (M₁.H p) v)
    rw [Pos.left (M₁.pos p)] at this
    rw [← this,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    have : defect M₁ M₂ T p 0 (bas K.E k) (ξ j) = 0 := by
      by_contra nz
      exact (M₂.pos p _ nz).ne' (zk j (Finset.mem_univ j))
    rw [this,smul_zero]
  rw [← (bas K.E).sum_repr' w,map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul,each,smul_zero]

include hT in
theorem parallel_apply (h₁ : M₁.Flat) (h₂ : M₂.Flat) (p : X) (w : K.E) (v : E₁) :
    M₂.conn.val p 0 w (T v) = T (M₁.conn.val p 0 w v) :=
  sub_eq_zero.mp (congrArg (fun A : E₁ →L[ℝ] E₂ => A v) (parallel M₁ M₂ hT h₁ h₂ p w))

include hT in
/-- The adjoint of an equivariant map is constant. -/
theorem adj_constant (h₁ : M₁.Flat) (h₂ : M₂.Flat) (p q : X) :
    adj M₁ M₂ T p = adj M₁ M₂ T q := by
  refine constant (adj_smooth M₁ M₂ T) (fun p => ContinuousLinearMap.ext fun w => ?_) p q
  rw [adj_deriv]
  have c₁ : M₁.chart p 0 = M₁.H p := congrArg M₁.H (K.centre p)
  have c₂ : M₂.chart p 0 = M₂.H p := congrArg M₂.H (K.centre p)
  have s₁ := M₁.sa p 0 w
  have s₂ := M₂.sa p 0 w
  rw [c₁] at s₁
  rw [c₂] at s₂
  refine ContinuousLinearMap.ext fun v => form_ext (M₁.pos p) fun u => ?_
  change ⟪op (M₁.H p) (adj M₁ M₂ T p (M₂.conn.val p 0 w v)-
    M₁.conn.val p 0 w (adj M₁ M₂ T p v)),u⟫ = ⟪op (M₁.H p) (0 : E₁),u⟫
  rw [map_sub,inner_sub_left,adj_inner,s₁,adj_inner,s₂,parallel_apply M₁ M₂ hT h₁ h₂,sub_self,
    map_zero,inner_zero_left]
end Two

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
