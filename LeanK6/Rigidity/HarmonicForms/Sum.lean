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

public import LeanK6.Rigidity.HarmonicForms.Exist

@[expose] public section

set_option autoImplicit false

/-! §4.1. The harmonic metric on a direct sum, and the harmonic metric of a
semisimple representation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

open Form

section Sum
variable {D D₁ D₂ : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup D₁] [InnerProductSpace ℂ D₁] [FiniteDimensional ℂ D₁]
  [NormedAddCommGroup D₂] [InnerProductSpace ℂ D₂] [FiniteDimensional ℂ D₂]

/-- A space decomposed as a sum of two spaces. -/
structure Halves (D D₁ D₂ : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup D₁] [InnerProductSpace ℂ D₁] [NormedAddCommGroup D₂]
    [InnerProductSpace ℂ D₂] where
  A₁ : D →L[ℝ] D₁
  A₂ : D →L[ℝ] D₂
  C₁ : D₁ →L[ℝ] D
  C₂ : D₂ →L[ℝ] D
  one₁ : ∀ v, A₁ (C₁ v) = v
  one₂ : ∀ v, A₂ (C₂ v) = v
  zero₁ : ∀ v, A₁ (C₂ v) = 0
  zero₂ : ∀ v, A₂ (C₁ v) = 0
  sum : ∀ v, C₁ (A₁ v)+C₂ (A₂ v) = v
  turn₁ : ∀ v, A₁ (turn D v) = turn D₁ (A₁ v)
  turn₂ : ∀ v, A₂ (turn D v) = turn D₂ (A₂ v)

variable (T : Halves D D₁ D₂)

/-- An operator on a summand transported by the two maps. -/
def carryL {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (C : E →L[ℝ] E') (A : E' →L[ℝ] E) :
    (E →L[ℝ] E) →L[ℝ] (E' →L[ℝ] E') :=
  (ContinuousLinearMap.compL ℝ E' E E' C).comp ((ContinuousLinearMap.compL ℝ E' E E).flip A)

theorem carryL_apply {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (C : E →L[ℝ] E') (A : E' →L[ℝ] E)
    (S : E →L[ℝ] E) (v : E') : carryL C A S v = C (S (A v)) := rfl

namespace Halves

/-- The form on the sum as an operator. -/
def σ (S₁ : D₁ →L[ℝ] D₁) (S₂ : D₂ →L[ℝ] D₂) : D →L[ℝ] D :=
  carryL (ContinuousLinearMap.adjoint T.A₁) T.A₁ S₁+carryL (ContinuousLinearMap.adjoint T.A₂) T.A₂ S₂

/-- The operator on the sum. -/
def κ (S₁ : D₁ →L[ℝ] D₁) (S₂ : D₂ →L[ℝ] D₂) : D →L[ℝ] D :=
  carryL T.C₁ T.A₁ S₁+carryL T.C₂ T.A₂ S₂

theorem σ_inner (S₁ : D₁ →L[ℝ] D₁) (S₂ : D₂ →L[ℝ] D₂) (v w : D) :
    ⟪T.σ S₁ S₂ v,w⟫ = ⟪S₁ (T.A₁ v),T.A₁ w⟫+⟪S₂ (T.A₂ v),T.A₂ w⟫ := by
  change ⟪ContinuousLinearMap.adjoint T.A₁ (S₁ (T.A₁ v))+
    ContinuousLinearMap.adjoint T.A₂ (S₂ (T.A₂ v)),w⟫ = _
  rw [inner_add_left,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]

theorem σ_κ (S₁ S₁' : D₁ →L[ℝ] D₁) (S₂ S₂' : D₂ →L[ℝ] D₂) :
    T.σ S₁ S₂*T.κ S₁' S₂' = T.σ (S₁*S₁') (S₂*S₂') := ContinuousLinearMap.ext fun v => by
  refine ext_inner_right ℝ fun w => ?_
  change ⟪T.σ S₁ S₂ (T.κ S₁' S₂' v),w⟫ = _
  rw [σ_inner,σ_inner]
  have h₁ : T.A₁ (T.κ S₁' S₂' v) = S₁' (T.A₁ v) := by
    change T.A₁ (T.C₁ (S₁' (T.A₁ v))+T.C₂ (S₂' (T.A₂ v))) = _
    rw [map_add,T.one₁,T.zero₁,add_zero]
  have h₂ : T.A₂ (T.κ S₁' S₂' v) = S₂' (T.A₂ v) := by
    change T.A₂ (T.C₁ (S₁' (T.A₁ v))+T.C₂ (S₂' (T.A₂ v))) = _
    rw [map_add,T.one₂,T.zero₂,zero_add]
  rw [h₁,h₂]; rfl

/-- The form on the sum. -/
def form (B₁ : Form (turnL D₁)) (B₂ : Form (turnL D₂)) : Form (turnL D) :=
  Form.mk (T.σ (op B₁) (op B₂)) (fun v w => by
    rw [σ_inner,real_inner_comm (T.σ (op B₁) (op B₂) w) v,σ_inner,sa' B₁ (T.A₁ v),
      sa' B₂ (T.A₂ v)])
  (fun v => by
    refine ext_inner_right ℝ fun w => ?_
    rw [σ_inner]
    change ⟪op B₁ (T.A₁ (turn D v)),T.A₁ w⟫+⟪op B₂ (T.A₂ (turn D v)),T.A₂ w⟫ =
      ⟪turn D (T.σ (op B₁) (op B₂) v),w⟫
    rw [T.turn₁,T.turn₂,turn_skew,σ_inner,T.turn₁,T.turn₂]
    have c₁ : op B₁ (turn D₁ (T.A₁ v)) = turn D₁ (op B₁ (T.A₁ v)) := Form.comm B₁ _
    have c₂ : op B₂ (turn D₂ (T.A₂ v)) = turn D₂ (op B₂ (T.A₂ v)) := Form.comm B₂ _
    rw [c₁,c₂,turn_skew,turn_skew]; ring)

theorem form_inner (B₁ : Form (turnL D₁)) (B₂ : Form (turnL D₂)) (v w : D) :
    ⟪op (T.form B₁ B₂) v,w⟫ = ⟪op B₁ (T.A₁ v),T.A₁ w⟫+⟪op B₂ (T.A₂ v),T.A₂ w⟫ := T.σ_inner _ _ v w

theorem form_pos {B₁ : Form (turnL D₁)} {B₂ : Form (turnL D₂)} (h₁ : B₁ ∈ Pos (turnL D₁))
    (h₂ : B₂ ∈ Pos (turnL D₂)) : T.form B₁ B₂ ∈ Pos (turnL D) := fun v nz => by
  rw [form_inner]
  by_cases z : T.A₁ v = 0
  · have : T.A₂ v ≠ 0 := fun z' => nz (by rw [← T.sum v,z,z',map_zero,map_zero,add_zero])
    exact add_pos_of_nonneg_of_pos (Pos.nonneg h₁ _) (h₂ _ this)
  · exact add_pos_of_pos_of_nonneg (h₁ _ z) (Pos.nonneg h₂ _)

theorem form_eq (B₁ : Form (turnL D₁)) (B₂ : Form (turnL D₂)) :
    T.form B₁ B₂ = proj (turnL D) (T.σ (op B₁) (op B₂)) := (proj_op _).symm
end Halves

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {ρ : Γ →* Module.End ℂ D} {ρ₁ : Γ →* Module.End ℂ D₁} {ρ₂ : Γ →* Module.End ℂ D₂}
  (M₁ : K.Metric (cpx ρ₁)) (M₂ : K.Metric (cpx ρ₂))
  (e₁ : ∀ g v, T.A₁ (ρ g v) = ρ₁ g (T.A₁ v)) (e₂ : ∀ g v, T.A₂ (ρ g v) = ρ₂ g (T.A₂ v))

/-- The metric on the sum. -/
def sumMetric : K.Metric (cpx ρ) where
  H p := T.form (M₁.H p) (M₂.H p)
  smooth p := by
    have h₁ : ContDiffOn ℝ ∞ (fun x => carryL (ContinuousLinearMap.adjoint T.A₁) T.A₁
        (op (M₁.H (K.c p x)))) (ball 0 (K.r p)) :=
      (carryL (ContinuousLinearMap.adjoint T.A₁) T.A₁).contDiff.comp_contDiffOn
        (op_smooth.comp_contDiffOn (M₁.smooth p))
    have h₂ : ContDiffOn ℝ ∞ (fun x => carryL (ContinuousLinearMap.adjoint T.A₂) T.A₂
        (op (M₂.H (K.c p x)))) (ball 0 (K.r p)) :=
      (carryL (ContinuousLinearMap.adjoint T.A₂) T.A₂).contDiff.comp_contDiffOn
        (op_smooth.comp_contDiffOn (M₂.smooth p))
    exact ((proj (turnL D)).contDiff.comp_contDiffOn (h₁.add h₂)).congr fun x _ => T.form_eq _ _
  pos p := T.form_pos (M₁.pos p) (M₂.pos p)
  equiv g p := by
    refine ext_form fun v => ?_
    rw [Pair.twist_form,T.form_inner,T.form_inner,M₁.equiv,M₂.equiv,Pair.twist_form,Pair.twist_form]
    change _ = ⟪op (M₁.H p) (T.A₁ (ρ g⁻¹ v)),T.A₁ (ρ g⁻¹ v)⟫+
      ⟪op (M₂.H p) (T.A₂ (ρ g⁻¹ v)),T.A₂ (ρ g⁻¹ v)⟫
    rw [e₁,e₂]; rfl

/-- The connection of the metric on the sum. -/
theorem sumMetric_conn (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    (sumMetric T M₁ M₂ e₁ e₂).conn.val p x v = T.κ (M₁.conn.val p x v) (M₂.conn.val p x v) := by
  set M := sumMetric T M₁ M₂ e₁ e₂ with hM
  have s₁ : DifferentiableAt ℝ (M₁.chart p) x := (M₁.smooth.at p hx).differentiableAt (by simp)
  have s₂ : DifferentiableAt ℝ (M₂.chart p) x := (M₂.smooth.at p hx).differentiableAt (by simp)
  have s : DifferentiableAt ℝ (M.chart p) x := (M.smooth.at p hx).differentiableAt (by simp)
  have d₁ : HasFDerivAt (fun y => carryL (ContinuousLinearMap.adjoint T.A₁) T.A₁
      (op (M₁.chart p y))) _ x := (carryL (ContinuousLinearMap.adjoint T.A₁) T.A₁).hasFDerivAt.comp x
        ((op (J := turnL D₁)).hasFDerivAt.comp x s₁.hasFDerivAt)
  have d₂ : HasFDerivAt (fun y => carryL (ContinuousLinearMap.adjoint T.A₂) T.A₂
      (op (M₂.chart p y))) _ x := (carryL (ContinuousLinearMap.adjoint T.A₂) T.A₂).hasFDerivAt.comp x
        ((op (J := turnL D₂)).hasFDerivAt.comp x s₂.hasFDerivAt)
  have d : HasFDerivAt (fun y => op (M.chart p y)) _ x :=
    (op (J := turnL D)).hasFDerivAt.comp x s.hasFDerivAt
  have u : op (fderiv ℝ (M.chart p) x v) =
      T.σ (op (fderiv ℝ (M₁.chart p) x v)) (op (fderiv ℝ (M₂.chart p) x v)) :=
    congrArg (fun S : K.E →L[ℝ] (D →L[ℝ] D) => S v) (d.unique (d₁.fun_add d₂))
  have r₁ : op (fderiv ℝ (M₁.chart p) x v) = op (M₁.chart p x)*M₁.conn.val p x v :=
    ContinuousLinearMap.ext fun w => (Pos.right (M₁.pos _) _).symm
  have r₂ : op (fderiv ℝ (M₂.chart p) x v) = op (M₂.chart p x)*M₂.conn.val p x v :=
    ContinuousLinearMap.ext fun w => (Pos.right (M₂.pos _) _).symm
  rw [r₁,r₂,← T.σ_κ] at u
  refine ContinuousLinearMap.ext fun w => ?_
  change op (inv (M.chart p x)) (op (fderiv ℝ (M.chart p) x v) w) = _
  rw [u]
  exact Pos.left (M.pos _) _

/-- The metric on the sum is harmonic. -/
theorem sumMetric_flat (h₁ : M₁.Flat) (h₂ : M₂.Flat) : (sumMetric T M₁ M₂ e₁ e₂).Flat := fun p => by
  have h0 := centre_mem (K := K) p
  have e : ∀ v w, fderiv ℝ ((sumMetric T M₁ M₂ e₁ e₂).conn.val p) 0 v w =
      T.κ (fderiv ℝ (M₁.conn.val p) 0 v w) (fderiv ℝ (M₂.conn.val p) 0 v w) := fun v w => by
    have d := (ContinuousLinearMap.apply ℝ (D →L[ℝ] D) w).hasFDerivAt.comp (0 : K.E)
      ((sumMetric T M₁ M₂ e₁ e₂).conn.diff p h0).hasFDerivAt
    have d₁ := (carryL T.C₁ T.A₁).hasFDerivAt.comp (0 : K.E)
      ((ContinuousLinearMap.apply ℝ (D₁ →L[ℝ] D₁) w).hasFDerivAt.comp (0 : K.E)
        (M₁.conn.diff p h0).hasFDerivAt)
    have d₂ := (carryL T.C₂ T.A₂).hasFDerivAt.comp (0 : K.E)
      ((ContinuousLinearMap.apply ℝ (D₂ →L[ℝ] D₂) w).hasFDerivAt.comp (0 : K.E)
        (M₂.conn.diff p h0).hasFDerivAt)
    have e : (fun x => (sumMetric T M₁ M₂ e₁ e₂).conn.val p x w) =ᶠ[𝓝 0] fun x =>
        carryL T.C₁ T.A₁ (M₁.conn.val p x w)+carryL T.C₂ T.A₂ (M₂.conn.val p x w) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      exact sumMetric_conn T M₁ M₂ e₁ e₂ p hx w
    exact congrArg (fun S : K.E →L[ℝ] (D →L[ℝ] D) => S v)
      (d.unique ((d₁.fun_add d₂).congr_of_eventuallyEq e))
  have z₁ : ∑ k, fderiv ℝ (M₁.conn.val p) 0 (bas K.E k) (bas K.E k) = 0 := h₁ p
  have z₂ : ∑ k, fderiv ℝ (M₂.conn.val p) 0 (bas K.E k) (bas K.E k) = 0 := h₂ p
  rw [Field.flat,Finset.sum_congr rfl fun k _ => e (bas K.E k) (bas K.E k)]
  change ∑ k, (carryL T.C₁ T.A₁ _+carryL T.C₂ T.A₂ _) = 0
  rw [Finset.sum_add_distrib,← map_sum,← map_sum,z₁,z₂,map_zero,map_zero,add_zero]
end ClosedHermitianForm
end Sum

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

/-- The metric on a zero space. -/
theorem exists_null {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
    [Subsingleton D] (ρ : Γ →* Module.End ℂ D) : ∃ M : K.Metric (cpx ρ), M.Flat :=
  ⟨⟨fun _ => Form.mk 1 (fun _ _ => rfl) fun _ => rfl,fun _ => contDiffOn_const,
    fun _ v hv => (hv (Subsingleton.elim v 0)).elim,fun _ _ => Form.op_injective
      (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)⟩,fun _ =>
        ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- A semisimple representation has a harmonic metric. -/
theorem exists_flat_semisimple [Nonempty X] : ∀ (E : Type) [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Γ →* Module.End ℂ E), Semisimple ρ →
      ∀ (n : ℕ) (e : E ≃ₗ[ℂ] Std n), ∃ M : K.Metric (cpx (moved ρ e)), M.Flat := by
  refine semisimple_induct ?_ ?_ ?_ ?_
  · intro E _ _ _ _ ρ n e
    have : Subsingleton (Std n) := e.symm.toEquiv.subsingleton
    exact exists_null _
  · intro m ρ s n e
    have : Nontrivial (Std n) := e.symm.toEquiv.nontrivial
    exact K.exists_flat (s.moved e)
  · intro E D _ _ _ _ _ _ ρ σ _ _ hE hD n e
    let eE : E ≃ₗ[ℂ] Std (finrank ℂ E) := LinearEquiv.ofFinrankEq _ _ (by simp)
    let eD : D ≃ₗ[ℂ] Std (finrank ℂ D) := LinearEquiv.ofFinrankEq _ _ (by simp)
    obtain ⟨M₁,f₁⟩ := hE _ eE
    obtain ⟨M₂,f₂⟩ := hD _ eD
    let A₁ : Std n →ₗ[ℂ] Std (finrank ℂ E) := eE.toLinearMap ∘ₗ LinearMap.fst ℂ E D ∘ₗ
      e.symm.toLinearMap
    let A₂ : Std n →ₗ[ℂ] Std (finrank ℂ D) := eD.toLinearMap ∘ₗ LinearMap.snd ℂ E D ∘ₗ
      e.symm.toLinearMap
    let C₁ : Std (finrank ℂ E) →ₗ[ℂ] Std n := e.toLinearMap ∘ₗ LinearMap.inl ℂ E D ∘ₗ
      eE.symm.toLinearMap
    let C₂ : Std (finrank ℂ D) →ₗ[ℂ] Std n := e.toLinearMap ∘ₗ LinearMap.inr ℂ E D ∘ₗ
      eD.symm.toLinearMap
    let T : Halves (Std n) (Std (finrank ℂ E)) (Std (finrank ℂ D)) := {
      A₁ := LinearMap.toContinuousLinearMap (A₁.restrictScalars ℝ)
      A₂ := LinearMap.toContinuousLinearMap (A₂.restrictScalars ℝ)
      C₁ := LinearMap.toContinuousLinearMap (C₁.restrictScalars ℝ)
      C₂ := LinearMap.toContinuousLinearMap (C₂.restrictScalars ℝ)
      one₁ := fun v => by
        change eE (e.symm (e (eE.symm v,0))).1 = v
        rw [e.symm_apply_apply]; exact eE.apply_symm_apply v
      one₂ := fun v => by
        change eD (e.symm (e (0,eD.symm v))).2 = v
        rw [e.symm_apply_apply]; exact eD.apply_symm_apply v
      zero₁ := fun v => by
        change eE (e.symm (e (0,eD.symm v))).1 = 0
        rw [e.symm_apply_apply]; exact map_zero eE
      zero₂ := fun v => by
        change eD (e.symm (e (eE.symm v,0))).2 = 0
        rw [e.symm_apply_apply]; exact map_zero eD
      sum := fun v => by
        change e (eE.symm (eE (e.symm v).1),0)+e (0,eD.symm (eD (e.symm v).2)) = v
        rw [eE.symm_apply_apply,eD.symm_apply_apply,← map_add,Prod.mk_add_mk,add_zero,zero_add]
        exact e.apply_symm_apply v
      turn₁ := fun v => map_smul A₁ Complex.I v
      turn₂ := fun v => map_smul A₂ Complex.I v }
    refine ⟨sumMetric T M₁ M₂ (fun g v => ?_) (fun g v => ?_),sumMetric_flat T M₁ M₂ _ _ f₁ f₂⟩
    · change eE (e.symm (e (sumRep ρ σ g (e.symm v)))).1 = eE (ρ g (eE.symm (eE (e.symm v).1)))
      rw [e.symm_apply_apply,eE.symm_apply_apply]; rfl
    · change eD (e.symm (e (sumRep ρ σ g (e.symm v)))).2 = eD (σ g (eD.symm (eD (e.symm v).2)))
      rw [e.symm_apply_apply,eD.symm_apply_apply]; rfl
  · intro E D _ _ _ _ _ _ ρ σ e he hE n e'
    have : moved ρ (e.trans e') = moved σ e' := MonoidHom.ext fun g => LinearMap.ext fun v => by
      change e' (e (ρ g (e.symm (e'.symm v)))) = e' (σ g (e'.symm v))
      rw [he,e.apply_symm_apply]
    rw [← this]
    exact hE n (e.trans e')
end ClosedHermitianForm
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
