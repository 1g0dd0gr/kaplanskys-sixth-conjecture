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

public import LeanK6.Rigidity.HarmonicForms.Metric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

set_option autoImplicit false

/-! §4.1. The space of self-adjoint operators which commute with a given
operator, for example the complex linear ones, the cone of metrics, and
the action of a group on metrics. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The self-adjoint operators which commute with `J`, as a subspace. -/
def formSub (J : E →L[ℝ] E) : Submodule ℝ (E →L[ℝ] E) where
  carrier := {B | (∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) ∧ ∀ v, B (J v) = J (B v)}
  add_mem' {B C} hB hC := ⟨fun v w => by
      change ⟪B v+C v,w⟫ = ⟪v,B w+C w⟫
      rw [inner_add_left,inner_add_right,hB.1,hC.1],fun v => by
      change B (J v)+C (J v) = J (B v+C v)
      rw [hB.2,hC.2,map_add]⟩
  zero_mem' := ⟨fun v w => by
      change ⟪(0 : E),w⟫ = ⟪v,(0 : E)⟫
      rw [inner_zero_left,inner_zero_right],fun v => (map_zero J).symm⟩
  smul_mem' r B hB := ⟨fun v w => by
      change ⟪r • B v,w⟫ = ⟪v,r • B w⟫
      rw [real_inner_smul_left,real_inner_smul_right,hB.1],fun v => by
      change r • B (J v) = J (r • B v)
      rw [hB.2,map_smul]⟩

/-- The self-adjoint operators which commute with `J`. -/
def Form (J : E →L[ℝ] E) : Type := ↥(formSub J)

namespace Form
variable {J : E →L[ℝ] E}

instance : NormedAddCommGroup (Form J) := inferInstanceAs (NormedAddCommGroup ↥(formSub J))
instance : NormedSpace ℝ (Form J) := inferInstanceAs (NormedSpace ℝ ↥(formSub J))
instance : FiniteDimensional ℝ (Form J) := inferInstanceAs (FiniteDimensional ℝ ↥(formSub J))

/-- The underlying operator, as a linear map. -/
def opₗ : Form J →ₗ[ℝ] (E →L[ℝ] E) := (formSub J).subtype

/-- The underlying operator. -/
def op : Form J →L[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap opₗ

theorem op_smooth : ContDiff ℝ ∞ (op : Form J → E →L[ℝ] E) := (op (J := J)).contDiff (n := ∞)

theorem proj_smoothₗ (T : (E →L[ℝ] E) →L[ℝ] Form J) : ContDiff ℝ ∞ T := T.contDiff (n := ∞)

theorem norm_op (B : Form J) : ‖op B‖ = ‖B‖ := rfl

/-- An operator with the required properties. -/
def mk (B : E →L[ℝ] E) (h₁ : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) (h₂ : ∀ v, B (J v) = J (B v)) : Form J :=
  ⟨B,h₁,h₂⟩

theorem op_mk (B : E →L[ℝ] E) (h₁ : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) (h₂ : ∀ v, B (J v) = J (B v)) :
    op (mk B h₁ h₂) = B := rfl

theorem op_add (B C : Form J) (v : E) : op (B+C) v = op B v+op C v := rfl
theorem op_sub (B C : Form J) (v : E) : op (B-C) v = op B v-op C v := rfl
theorem op_neg (B : Form J) (v : E) : op (-B) v = -op B v := rfl
theorem op_smul (r : ℝ) (B : Form J) (v : E) : op (r • B) v = r • op B v := rfl
theorem op_zero (v : E) : op (0 : Form J) v = 0 := rfl

theorem op_injective : Function.Injective (op : Form J → E →L[ℝ] E) := Subtype.val_injective

theorem sa (B : Form J) (v w : E) : ⟪op B v,w⟫ = ⟪v,op B w⟫ := B.2.1 v w

theorem sa' (B : Form J) (v w : E) : ⟪op B v,w⟫ = ⟪op B w,v⟫ := by rw [sa,real_inner_comm]

theorem comm (B : Form J) (v : E) : op B (J v) = J (op B v) := B.2.2 v

theorem polar (B : Form J) (v w : E) :
    4*⟪op B v,w⟫ = ⟪op B (v+w),v+w⟫-⟪op B (v-w),v-w⟫ := by
  rw [map_add,map_sub]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  rw [sa' B w v]; ring

theorem ext_form {B C : Form J} (h : ∀ v, ⟪op B v,v⟫ = ⟪op C v,v⟫) : B = C := by
  refine op_injective (ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_)
  have h₁ := polar B v w
  have h₂ := polar C v w
  rw [h,h] at h₁
  linarith

/-- The norm is bounded by the values of the form. -/
theorem norm_le {B : Form J} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ v, |⟪op B v,v⟫| ≤ C*‖v‖^2) : ‖B‖ ≤ C := by
  rw [← norm_op]
  refine ContinuousLinearMap.opNorm_le_bound _ C0 fun v => ?_
  rcases eq_or_ne (op B v) 0 with z | nz
  · rw [z,norm_zero]; positivity
  have pB : 0 < ‖op B v‖ := norm_pos_iff.mpr nz
  set w := (‖v‖/‖op B v‖) • op B v with hw
  have nw : ‖w‖ = ‖v‖ := by
    rw [hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ pB.ne']
  have e : ⟪op B v,w⟫ = ‖v‖*‖op B v‖ := by
    rw [hw,real_inner_smul_right,real_inner_self_eq_norm_sq]; field_simp
  have p := polar B v w
  have h₁ := (abs_le.mp (h (v+w))).2
  have h₂ := (abs_le.mp (h (v-w))).1
  have q := parallelogram_law_with_norm ℝ v w
  rw [nw] at q
  rw [e] at p
  have k : ‖v‖*‖op B v‖ ≤ ‖v‖*(C*‖v‖) := by nlinarith
  rcases (norm_nonneg v).eq_or_lt with v0 | pv
  · exfalso
    refine nz ?_
    rw [norm_eq_zero.mp v0.symm,map_zero]
  · exact le_of_mul_le_mul_left k pv

theorem form_le (B : Form J) (v : E) : |⟪op B v,v⟫| ≤ ‖B‖*‖v‖^2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖op B v‖*‖v‖ ≤ ‖op B‖*‖v‖*‖v‖ := by gcongr; exact (op B).le_opNorm v
    _ = _ := by rw [norm_op]; ring

variable (J) in
theorem exists_proj : ∃ π : (E →L[ℝ] E) →ₗ[ℝ] Form J, ∀ B, π (op B) = B := by
  obtain ⟨π,hπ⟩ := LinearMap.exists_leftInverse_of_injective (opₗ (J := J))
    (LinearMap.ker_eq_bot.mpr op_injective)
  exact ⟨π,fun B => congrArg (fun f : Form J →ₗ[ℝ] Form J => f B) hπ⟩

variable (J) in
/-- A projection onto the self-adjoint operators which commute with `J`. -/
def proj : (E →L[ℝ] E) →L[ℝ] Form J := LinearMap.toContinuousLinearMap (exists_proj J).choose

theorem proj_op (B : Form J) : proj J (op B) = B := (exists_proj J).choose_spec B

theorem proj_of {B : E →L[ℝ] E} (C : Form J) (h : op C = B) : op (proj J B) = B := by
  rw [← h,proj_op]

/-- The metrics. -/
def Pos (J : E →L[ℝ] E) : Set (Form J) := {B | ∀ v, v ≠ 0 → 0 < ⟪op B v,v⟫}

theorem Pos.nonneg {B : Form J} (h : B ∈ Pos J) (v : E) : 0 ≤ ⟪op B v,v⟫ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [inner_zero_right]
  · exact (h v hv).le

/-- A metric is bounded below. -/
theorem Pos.low {B : Form J} (h : B ∈ Pos J) : ∃ c, 0 < c ∧ ∀ v, c*‖v‖^2 ≤ ⟪op B v,v⟫ := by
  rcases subsingleton_or_nontrivial E with s | n
  · refine ⟨1,one_pos,fun v => ?_⟩
    rw [Subsingleton.elim v 0]; simp
  have c : Continuous fun v : E => ⟪op B v,v⟫ := (op B).continuous.inner continuous_id
  obtain ⟨v,hv,mv⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) c.continuousOn
  have nv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  refine ⟨_,h v (norm_ne_zero_iff.mp (by rw [nv]; exact one_ne_zero)),fun w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have pw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have m := mv (a := ‖w‖⁻¹ • w) (mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pw.ne']))
  change _ ≤ ⟪op B (‖w‖⁻¹ • w),‖w‖⁻¹ • w⟫ at m
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← mul_inv,inv_mul_eq_div,le_div_iff₀ (by positivity)] at m
  rw [pow_two]; exact m

theorem pos_open : IsOpen (Pos J) := by
  refine Metric.isOpen_iff.mpr fun B hB => ?_
  obtain ⟨c,c0,hc⟩ := Pos.low hB
  refine ⟨c,c0,fun C hC v hv => ?_⟩
  rw [mem_ball_iff_norm] at hC
  have pv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h₁ := (abs_le.mp (form_le (C-B) v)).1
  have h₂ : ⟪op (C-B) v,v⟫ = ⟪op C v,v⟫-⟪op B v,v⟫ := by
    rw [map_sub]; exact inner_sub_left _ _ _
  have h₃ : ‖C-B‖*‖v‖^2 < c*‖v‖^2 := mul_lt_mul_of_pos_right hC (by positivity)
  have := hc v
  linarith

theorem Pos.unit {B : Form J} (h : B ∈ Pos J) : IsUnit (op B) := by
  have inj : Function.Injective (op B) := (injective_iff_map_eq_zero (op B)).mpr fun v hv => by
    by_contra nz
    have := h v nz
    rw [hv,inner_zero_left] at this
    exact lt_irrefl _ this
  have surj : Function.Surjective (op B) :=
    (LinearMap.injective_iff_surjective (f := (op B : E →ₗ[ℝ] E))).mp inj
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (op B : E →ₗ[ℝ] E) ⟨inj,surj⟩).toContinuousLinearEquiv
  exact ⟨⟨op B,e.symm,ContinuousLinearMap.ext fun v => e.apply_symm_apply v,
    ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩,rfl⟩

/-- The inverse of a metric. -/
def inv (B : Form J) : Form J := proj J (Ring.inverse (op B))

theorem Pos.inv_coe {B : Form J} (h : B ∈ Pos J) : op (inv B) = Ring.inverse (op B) := by
  have r : ∀ v, op B (Ring.inverse (op B) v) = v := fun v =>
    congrArg (fun C : E →L[ℝ] E => C v) (Ring.mul_inverse_cancel _ (Pos.unit h))
  have l : ∀ v, Ring.inverse (op B) (op B v) = v := fun v =>
    congrArg (fun C : E →L[ℝ] E => C v) (Ring.inverse_mul_cancel _ (Pos.unit h))
  refine proj_of (mk (Ring.inverse (op B)) (fun v w => ?_) fun v => ?_) (op_mk _ _ _)
  · conv_lhs => rw [← r w]
    conv_rhs => rw [← r v]
    rw [sa]
  · conv_lhs => rw [← r v,← comm,l]

theorem Pos.right {B : Form J} (h : B ∈ Pos J) (v : E) : op B (op (inv B) v) = v := by
  rw [Pos.inv_coe h]
  exact congrArg (fun C : E →L[ℝ] E => C v) (Ring.mul_inverse_cancel _ (Pos.unit h))

theorem Pos.left {B : Form J} (h : B ∈ Pos J) (v : E) : op (inv B) (op B v) = v := by
  rw [Pos.inv_coe h]
  exact congrArg (fun C : E →L[ℝ] E => C v) (Ring.inverse_mul_cancel _ (Pos.unit h))

theorem Pos.inv_form {B : Form J} (h : B ∈ Pos J) (v : E) :
    ⟪op (inv B) v,v⟫ = ⟪op B (op (inv B) v),op (inv B) v⟫ := by
  rw [Pos.right h,real_inner_comm]

theorem Pos.inv_mem {B : Form J} (h : B ∈ Pos J) : inv B ∈ Pos J := fun v hv => by
  rw [Pos.inv_form h]
  refine h _ fun z => hv ?_
  rw [← Pos.right h v,z,map_zero]

theorem inv_unique {B C : Form J} (hB : B ∈ Pos J) (h : ∀ v, op B (op C v) = v) : C = inv B :=
  op_injective (ContinuousLinearMap.ext fun v => by
    have := Pos.left hB (op C v)
    rw [h] at this; exact this.symm)

theorem Pos.inv_inv {B : Form J} (h : B ∈ Pos J) : inv (inv B) = B :=
  (inv_unique (Pos.inv_mem h) (Pos.left h)).symm

theorem ring_smooth : ContDiffOn ℝ ∞ (fun B : Form J => Ring.inverse (op B)) (Pos J) :=
  fun B hB => by
  obtain ⟨u,hu⟩ := Pos.unit hB
  have h₁ : ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → _) (op B) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  exact (h₁.comp B op_smooth.contDiffAt).contDiffWithinAt

theorem inv_smooth : ContDiffOn ℝ ∞ (inv : Form J → Form J) (Pos J) :=
  (proj J).contDiff.comp_contDiffOn ring_smooth

/-- The product of three self-adjoint operators. -/
def sand (B C : Form J) : Form J := mk (op B*op C*op B) (fun v w => by
  change ⟪op B (op C (op B v)),w⟫ = ⟪v,op B (op C (op B w))⟫
  rw [sa,sa,sa]) fun v => by
  change op B (op C (op B (J v))) = J (op B (op C (op B v)))
  rw [comm,comm,comm]

theorem sand_apply (B C : Form J) (v : E) : op (sand B C) v = op B (op C (op B v)) := rfl

theorem sand_form (B C : Form J) (v w : E) : ⟪op (sand B C) v,w⟫ = ⟪op C (op B v),op B w⟫ := by
  rw [sand_apply,sa]

theorem sand_eq (B C : Form J) : sand B C = proj J (op B*op C*op B) := (proj_op _).symm

/-- The Cauchy–Schwarz inequality for a form without negative values. -/
theorem null {B : Form J} (h : ∀ w, 0 ≤ ⟪op B w,w⟫) {v : E} (hv : ⟪op B v,v⟫ = 0) : op B v = 0 := by
  by_contra nz
  have p : 0 < ‖op B v‖^2 := by have := norm_pos_iff.mpr nz; positivity
  set a := ‖op B v‖^2
  set b := ⟪op B (op B v),op B v⟫
  have e : ∀ s : ℝ, ⟪op B (v+s • op B v),v+s • op B v⟫ = 2*s*a+s^2*b := fun s => by
    rw [map_add,map_smul]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [hv,sa' B (op B v) v,real_inner_self_eq_norm_sq]; ring
  have b0 : 0 ≤ b := h _
  have := h (v+(-(a/(b+1))) • op B v)
  rw [e] at this
  have q : 2*(-(a/(b+1)))*a+(-(a/(b+1)))^2*b = -(a^2/(b+1))*(2-b/(b+1)) := by
    field_simp; ring
  have r : b/(b+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have : 0 < a^2/(b+1)*(2-b/(b+1)) := mul_pos (by positivity) (by linarith)
  linarith
end Form

/-- A representation with its dual, both commuting with `J`. -/
@[ext] structure Pair (Γ : Type) [Group Γ] (J : E →L[ℝ] E) where
  ρ : Γ →* (E →L[ℝ] E)
  ρ' : Γ →* (E →L[ℝ] E)
  lin : ∀ g v, ρ g (J v) = J (ρ g v)
  lin' : ∀ g v, ρ' g (J v) = J (ρ' g v)
  dual : ∀ g v w, ⟪ρ g v,ρ' g w⟫ = ⟪v,w⟫

namespace Pair
variable {Γ : Type} [Group Γ] {J : E →L[ℝ] E} (P : Pair Γ J)

/-- The dual representation with the given one. -/
def flip : Pair Γ J := ⟨P.ρ',P.ρ,P.lin',P.lin,fun g v w => by
  rw [real_inner_comm,P.dual,real_inner_comm]⟩

theorem flip_flip : P.flip.flip = P := rfl

theorem dual_left (g : Γ) (v w : E) : ⟪P.ρ' g v,w⟫ = ⟪v,P.ρ g⁻¹ w⟫ := by
  conv_lhs => rw [← Net.rep_inv' (ρ := P.ρ) g w,real_inner_comm,P.dual]
  rw [real_inner_comm]

theorem dual_right (g : Γ) (v w : E) : ⟪v,P.ρ' g w⟫ = ⟪P.ρ g⁻¹ v,w⟫ := by
  rw [real_inner_comm,dual_left,real_inner_comm]

/-- The action of an element on forms. -/
def move (g : Γ) (B : Form J) : Form J := Form.mk (P.ρ' g*Form.op B*P.ρ g⁻¹) (fun v w => by
  change ⟪P.ρ' g (Form.op B (P.ρ g⁻¹ v)),w⟫ = ⟪v,P.ρ' g (Form.op B (P.ρ g⁻¹ w))⟫
  rw [P.dual_left,Form.sa,P.dual_right]) fun v => by
  change P.ρ' g (Form.op B (P.ρ g⁻¹ (J v))) = J (P.ρ' g (Form.op B (P.ρ g⁻¹ v)))
  rw [P.lin,Form.comm,P.lin']

theorem move_apply (g : Γ) (B : Form J) (v : E) :
    Form.op (P.move g B) v = P.ρ' g (Form.op B (P.ρ g⁻¹ v)) := rfl

/-- The action of an element on forms, as a linear map. -/
def act (g : Γ) : Form J →ₗ[ℝ] Form J where
  toFun := P.move g
  map_add' B C := Form.op_injective (ContinuousLinearMap.ext fun v => by
    rw [Form.op_add,move_apply,move_apply,move_apply,Form.op_add,map_add])
  map_smul' r B := Form.op_injective (ContinuousLinearMap.ext fun v => by
    rw [RingHom.id_apply,Form.op_smul,move_apply,move_apply,Form.op_smul,map_smul])

theorem act_apply (g : Γ) (B : Form J) (v : E) :
    Form.op (P.act g B) v = P.ρ' g (Form.op B (P.ρ g⁻¹ v)) := rfl

/-- The action on forms. -/
def twist : Γ →* (Form J →L[ℝ] Form J) where
  toFun g := LinearMap.toContinuousLinearMap (P.act g)
  map_one' := ContinuousLinearMap.ext fun B => Form.op_injective (ContinuousLinearMap.ext fun v => by
    change Form.op (P.act 1 B) v = Form.op B v
    rw [act_apply,inv_one,map_one,map_one]; rfl)
  map_mul' g h := ContinuousLinearMap.ext fun B => Form.op_injective
    (ContinuousLinearMap.ext fun v => by
      change Form.op (P.act (g*h) B) v = Form.op (P.act g (P.act h B)) v
      rw [act_apply,act_apply,act_apply,mul_inv_rev,map_mul,map_mul]; rfl)

theorem twist_apply (g : Γ) (B : Form J) (v : E) :
    Form.op (P.twist g B) v = P.ρ' g (Form.op B (P.ρ g⁻¹ v)) := rfl

theorem twist_form (g : Γ) (B : Form J) (v w : E) :
    ⟪Form.op (P.twist g B) v,w⟫ = ⟪Form.op B (P.ρ g⁻¹ v),P.ρ g⁻¹ w⟫ := by
  rw [twist_apply,P.dual_left]

theorem twist_pos (g : Γ) {B : Form J} (h : B ∈ Form.Pos J) : P.twist g B ∈ Form.Pos J :=
  fun v hv => by
    rw [twist_form]
    refine h _ fun z => hv ?_
    rw [← Net.rep_inv' (ρ := P.ρ) g v,z,map_zero]

/-- The inverse metrics are metrics for the dual representation. -/
theorem twist_inv (g : Γ) {B : Form J} (h : B ∈ Form.Pos J) :
    P.flip.twist g (Form.inv B) = Form.inv (P.twist g B) := by
  refine Form.inv_unique (P.twist_pos g h) fun v => ?_
  rw [twist_apply,twist_apply]
  change P.ρ' g (Form.op B (P.ρ g⁻¹ (P.ρ g (Form.op (Form.inv B) (P.ρ' g⁻¹ v))))) = v
  rw [Net.rep_inv (ρ := P.ρ),Form.Pos.right h,Net.rep_inv' (ρ := P.ρ')]

/-- The product with a form for the dual representation. -/
theorem twist_sand (g : Γ) (B C : Form J) :
    Form.sand (P.twist g B) (P.flip.twist g C) = P.twist g (Form.sand B C) := by
  refine Form.op_injective (ContinuousLinearMap.ext fun v => ?_)
  rw [Form.sand_apply,twist_apply,twist_apply,twist_apply,twist_apply,Form.sand_apply]
  change P.ρ' g (Form.op B (P.ρ g⁻¹ (P.ρ g (Form.op C (P.ρ' g⁻¹ (P.ρ' g _)))))) = _
  rw [Net.rep_inv (ρ := P.ρ),Net.rep_inv (ρ := P.ρ')]
end Pair

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
