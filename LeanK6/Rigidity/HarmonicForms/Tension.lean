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

public import LeanK6.Rigidity.HarmonicForms.Form
public import LeanK6.Rigidity.HarmonicForms.Cross

@[expose] public section

set_option autoImplicit false

/-! §4.1. The tension of an equivariant metric: the second order operator
applied to the metric, corrected by the square of its first derivatives.
It vanishes for harmonic metrics. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

/-- The derivatives of an operator applied to a fixed vector. -/
theorem twice_op {h : ℝ → Form J} {h₁ h₂ : Form J} (H : Twice h h₁ h₂) (v : E) :
    Twice (fun t => op (h t) v) (op h₁ v) (op h₂ v) :=
  (H.map op).map (ContinuousLinearMap.apply ℝ E v)

/-- The derivatives of a form along a moving vector. -/
theorem twice_move {h : ℝ → Form J} {h₁ h₂ : Form J} (H : Twice h h₁ h₂) (v w : E) :
    Twice (fun t => ⟪op (h t) (v+t • w),v+t • w⟫) (⟪op h₁ v,v⟫+2*⟪op (h 0) v,w⟫)
      (⟪op h₂ v,v⟫+4*⟪op h₁ v,w⟫+2*⟪op (h 0) w,w⟫) := by
  have U : Twice (fun t : ℝ => v+t • w) w 0 := by
    have := (Twice.const v).add (Twice.id.map ((ContinuousLinearMap.id ℝ ℝ).smulRight w))
    simpa using this
  have T := twice_form (H.map op) U
  have e₁ : ⟪op h₁ (v+(0 : ℝ) • w)+op (h 0) w,v+(0 : ℝ) • w⟫+⟪op (h 0) (v+(0 : ℝ) • w),w⟫ =
      ⟪op h₁ v,v⟫+2*⟪op (h 0) v,w⟫ := by
    rw [zero_smul,add_zero,inner_add_left,sa' (h 0) w v]; ring
  have e₂ : ⟪op h₂ (v+(0 : ℝ) • w)+(2 : ℝ) • op h₁ w+op (h 0) 0,v+(0 : ℝ) • w⟫+
      2*⟪op h₁ (v+(0 : ℝ) • w)+op (h 0) w,w⟫+⟪op (h 0) (v+(0 : ℝ) • w),(0 : E)⟫ =
      ⟪op h₂ v,v⟫+4*⟪op h₁ v,w⟫+2*⟪op (h 0) w,w⟫ := by
    rw [zero_smul,add_zero,map_zero,add_zero,inner_zero_right,inner_add_left,inner_add_left,
      real_inner_smul_left,sa' h₁ w v]; ring
  rw [e₁,e₂] at T
  exact T

/-- The derivatives of the inverse. -/
theorem twice_inverse {h k : ℝ → Form J} {h₁ h₂ k₁ k₂ : Form J} (H : Twice h h₁ h₂)
    (K : Twice k k₁ k₂) (e : ∀ᶠ t in 𝓝 0, ∀ v, op (k t) (op (h t) v) = v) (v : E) :
    op k₁ (op (h 0) v) = -op (k 0) (op h₁ v) ∧
      ⟪op h₂ v,v⟫+⟪op k₂ (op (h 0) v),op (h 0) v⟫ = 2*⟪op (k 0) (op h₁ v),op h₁ v⟫ := by
  have first : ∀ v, op k₁ (op (h 0) v) = -op (k 0) (op h₁ v) := fun v => by
    have T := Twice.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (K.map op) (twice_op H v)
    have C := (Twice.const v).congr (g := fun t => op (k t) (op (h t) v))
      (e.mono fun t ht => ht v)
    have u := (T.unique C).1
    exact eq_neg_of_add_eq_zero_left u
  refine ⟨first v,?_⟩
  have T := twice_form (K.map op) (twice_op H v)
  have C := ((twice_op H v).bilin (innerSL ℝ) (Twice.const v)).congr
    (g := fun t => ⟪op (k t) (op (h t) v),op (h t) v⟫) (e.mono fun t ht => by
      change ⟪op (k t) (op (h t) v),op (h t) v⟫ = ⟪op (h t) v,v⟫
      rw [ht v,real_inner_comm])
  have u := (T.unique C).2
  have e0 := e.self_of_nhds
  change ⟪op k₂ (op (h 0) v)+(2 : ℝ) • op k₁ (op h₁ v)+op (k 0) (op h₂ v),op (h 0) v⟫+
    2*⟪op k₁ (op (h 0) v)+op (k 0) (op h₁ v),op h₁ v⟫+⟪op (k 0) (op (h 0) v),op h₂ v⟫ =
      ⟪op h₂ v,v⟫+(2 : ℝ) • ⟪op h₁ v,(0 : E)⟫+⟪op (h 0) v,(0 : E)⟫ at u
  rw [first,neg_add_cancel,inner_zero_left,inner_zero_right,inner_zero_right,e0,inner_add_left,
    inner_add_left,real_inner_smul_left,sa' k₁ (op h₁ v),first,inner_neg_left,sa (k 0) (op h₂ v),
    e0,real_inner_comm (op h₂ v) v,smul_zero] at u
  linarith

namespace Form
/-- The symmetrized product of three self-adjoint operators. -/
def blend (B C D : Form J) : Form J := mk ((1/2 : ℝ) • (op B*op C*op D+op D*op C*op B)) (fun v w => by
  change ⟪(1/2 : ℝ) • (op B (op C (op D v))+op D (op C (op B v))),w⟫ =
    ⟪v,(1/2 : ℝ) • (op B (op C (op D w))+op D (op C (op B w)))⟫
  rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,sa,sa,sa,sa D,sa C,
    sa B,add_comm]) fun v => by
  change (1/2 : ℝ) • (op B (op C (op D (J v)))+op D (op C (op B (J v)))) =
    J ((1/2 : ℝ) • (op B (op C (op D v))+op D (op C (op B v))))
  rw [comm,comm,comm,comm,comm,comm,map_smul,map_add]

theorem blend_form (B C D : Form J) (v : E) : ⟪op (blend B C D) v,v⟫ = ⟪op C (op B v),op D v⟫ := by
  change ⟪(1/2 : ℝ) • (op B (op C (op D v))+op D (op C (op B v))),v⟫ = _
  rw [real_inner_smul_left,inner_add_left,sa B,sa D,sa' C (op D v)]; ring

theorem blend_eq (B C D : Form J) :
    blend B C D = proj J ((1/2 : ℝ) • (op B*op C*op D+op D*op C*op B)) := (proj_op _).symm

theorem sum_form {κ : Type} [Fintype κ] (r : ℝ) (f : κ → Form J) (u w : E) :
    ⟪op (r • ∑ k, f k) u,w⟫ = r*∑ k, ⟪op (f k) u,w⟫ := by
  rw [map_smul,map_sum]
  change ⟪r • (∑ k, op (f k)) u,w⟫ = _
  rw [real_inner_smul_left,sum_apply,sum_inner]

theorem form_smul (B : Form J) (r : ℝ) (v : E) : ⟪op B (r • v),r • v⟫ = r^2*⟪op B v,v⟫ := by
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]; ring

/-- Inversion reverses the order. -/
theorem inv_le {B C : Form J} (hB : B ∈ Pos J) (hC : C ∈ Pos J) {r : ℝ} (r0 : 0 < r)
    (h : ∀ w, ⟪op B w,w⟫ ≤ r*⟪op C w,w⟫) (w : E) :
    ⟪op (inv C) w,w⟫ ≤ r*⟪op (inv B) w,w⟫ := by
  have q := h (op (inv C) w)
  have p := Pos.nonneg hB (op (inv C) w-r • op (inv B) w)
  rw [Pos.right hC] at q
  rw [map_sub,map_smul,Pos.right hB] at p
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at p
  rw [sa B _ (op (inv B) w),Pos.right hB,real_inner_comm (op (inv C) w) w,
    real_inner_comm (op (inv B) w) w] at p
  rw [real_inner_comm (op (inv C) w) w] at q
  refine le_of_mul_le_mul_left ?_ r0
  linarith

section Smooth
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z} {f g h : Z → Form J}

theorem sand_smooth (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => sand (f x) (g x)) U := by
  have h₁ : ContDiffOn ℝ ∞ (fun x => op (f x)) U := op_smooth.comp_contDiffOn hf
  have h₂ : ContDiffOn ℝ ∞ (fun x => op (g x)) U := op_smooth.comp_contDiffOn hg
  have h₃ := (proj J).contDiff.comp_contDiffOn ((h₁.mul h₂).mul h₁)
  exact h₃.congr fun x _ => sand_eq _ _

theorem blend_smooth (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun x => blend (f x) (g x) (h x)) U := by
  have h₁ : ContDiffOn ℝ ∞ (fun x => op (f x)) U := op_smooth.comp_contDiffOn hf
  have h₂ : ContDiffOn ℝ ∞ (fun x => op (g x)) U := op_smooth.comp_contDiffOn hg
  have h₃ : ContDiffOn ℝ ∞ (fun x => op (h x)) U := op_smooth.comp_contDiffOn hh
  have h₄ := (proj J).contDiff.comp_contDiffOn
    ((((h₁.mul h₂).mul h₃).add ((h₃.mul h₂).mul h₁)).const_smul (1/2 : ℝ))
  exact h₄.congr fun x _ => blend_eq _ _ _
end Smooth
end Form

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W} {P : Pair Γ J}

/-- The inverse of an equivariant metric. -/
def invS (H : N.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J) : N.sect P.flip.twist :=
  ⟨fun p => inv (H.1 p),fun i => inv_smooth.comp (H.2.1 i) fun x _ => hH _,fun g p => by
    beta_reduce; rw [H.2.2,P.twist_inv g (hH p)]⟩

theorem invS_pos {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) (p : X) :
    (invS H hH).1 p ∈ Pos J := Pos.inv_mem (hH p)

theorem invS_invS {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) :
    invS (invS H hH) (invS_pos hH) = H :=
  Subtype.ext (funext fun p => Pos.inv_inv (hH p))

/-- The product of an equivariant form with a form for the dual representation. -/
def sandS (H : N.sect P.twist) (C : N.sect P.flip.twist) : N.sect P.twist :=
  ⟨fun p => sand (H.1 p) (C.1 p),fun i => sand_smooth (H.2.1 i) (C.2.1 i),fun g p => by
    beta_reduce; rw [H.2.2,C.2.2,P.twist_sand]⟩

/-- The tension of an equivariant metric. -/
def tension (H : N.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J) : N.sect P.twist :=
  (1/2 : ℝ) • (N.Lap _ H-sandS H (N.Lap _ (invS H hH)))

/-- The tension of the inverse metric. -/
theorem tension_inv {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) :
    tension (invS H hH) (invS_pos hH) = -sandS (invS H hH) (tension H hH) := by
  refine Subtype.ext (funext fun p => op_injective (ContinuousLinearMap.ext fun v => ?_))
  have l := Pos.left (hH p)
  have r := Pos.right (hH p)
  set K := inv (H.1 p)
  set A := (N.Lap _ (invS H hH)).1 p
  set B := (N.Lap _ H).1 p
  have e : (N.Lap P.flip.flip.twist (invS (invS H hH) (invS_pos hH))).1 p = B := by
    rw [invS_invS hH]; rfl
  change (1/2 : ℝ) • (op A v-op K (op ((N.Lap P.flip.flip.twist
    (invS (invS H hH) (invS_pos hH))).1 p) (op K v))) =
      -op K ((1/2 : ℝ) • (op B (op K v)-op (H.1 p) (op A (op (H.1 p) (op K v)))))
  rw [e,map_smul,map_sub,l,r,smul_sub,smul_sub]; abel

section Chart
variable {i : N.ι} {x : W}

/-- The metric in a chart. -/
abbrev inChart (H : N.sect P.twist) (i : N.ι) : W → Form J := fun z => H.1 (N.c i z)

theorem inverse_line {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) (hx : x ∈ ball (0 : W) 4)
    (ξ : W) (v : E) :
    ⟪op (hess (inChart H i) x ξ ξ) v,v⟫+
      ⟪op (hess (inChart (invS H hH) i) x ξ ξ) (op (H.1 (N.c i x)) v),op (H.1 (N.c i x)) v⟫ =
        2*⟪op (inv (H.1 (N.c i x))) (op (fderiv ℝ (inChart H i) x ξ) v),
          op (fderiv ℝ (inChart H i) x ξ) v⟫ := by
  have t₁ := twice_line (smooth_at isOpen_ball (H.2.1 i) hx 2) ξ
  have t₂ := twice_line (smooth_at isOpen_ball ((invS H hH).2.1 i) hx 2) ξ
  have := (twice_inverse t₁ t₂ (Eventually.of_forall fun t v => Pos.left (hH _) v) v).2
  simp only [zero_smul,add_zero] at this
  exact this

theorem inverse_pair {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) (hx : x ∈ ball (0 : W) 4)
    (ξ η : W) (v : E) :
    ⟪op (hess (inChart H i) x ξ η) v,v⟫+
      ⟪op (hess (inChart (invS H hH) i) x ξ η) (op (H.1 (N.c i x)) v),op (H.1 (N.c i x)) v⟫ =
        2*⟪op (inv (H.1 (N.c i x))) (op (fderiv ℝ (inChart H i) x ξ) v),
          op (fderiv ℝ (inChart H i) x η) v⟫ := by
  have s₁ := hess_symm (smooth_at isOpen_ball (H.2.1 i) hx 2) η ξ
  have s₂ := hess_symm (smooth_at isOpen_ball ((invS H hH).2.1 i) hx 2) η ξ
  have l₁ := inverse_line (i := i) hH hx (ξ+η) v
  have l₂ := inverse_line (i := i) hH hx ξ v
  have l₃ := inverse_line (i := i) hH hx η v
  have s₃ := sa' (inv (H.1 (N.c i x))) (op (fderiv ℝ (inChart H i) x ξ) v)
    (op (fderiv ℝ (inChart H i) x η) v)
  change hess (inChart H i) x η ξ = hess (inChart H i) x ξ η at s₁
  change hess (inChart (invS H hH) i) x η ξ = hess (inChart (invS H hH) i) x ξ η at s₂
  simp only [map_add,add_apply,inner_add_left,inner_add_right,s₁,s₂] at l₁
  linarith

/-- The tension in a chart, as a form. -/
theorem tension_form {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) (hx : x ∈ ball (0 : W) 4)
    {κ : Type} [Fintype κ] {ξ : κ → W} (hξ : Frame (N.a i x) ξ) (v : E) :
    ⟪op ((tension H hH).1 (N.c i x)) v,v⟫ = N.κ i*∑ k, (⟪op (hess (inChart H i) x (ξ k) (ξ k)) v,v⟫-
      ⟪op (inv (H.1 (N.c i x))) (op (fderiv ℝ (inChart H i) x (ξ k)) v),
        op (fderiv ℝ (inChart H i) x (ξ k)) v⟫) := by
  have l₁ : (N.Lap _ H).1 (N.c i x) = N.κ i • ∑ k, hess (inChart H i) x (ξ k) (ξ k) := by
    rw [hξ.lapl]; exact lap_chart H.2 i hx
  have l₂ : (N.Lap _ (invS H hH)).1 (N.c i x) =
      N.κ i • ∑ k, hess (inChart (invS H hH) i) x (ξ k) (ξ k) := by
    rw [hξ.lapl]; exact lap_chart (invS H hH).2 i hx
  change ⟪(1/2 : ℝ) • (op ((N.Lap _ H).1 (N.c i x)) v-op (H.1 (N.c i x))
    (op ((N.Lap _ (invS H hH)).1 (N.c i x)) (op (H.1 (N.c i x)) v))),v⟫ = _
  rw [real_inner_smul_left,inner_sub_left,sa (H.1 _),l₁,l₂,sum_form,sum_form,Finset.sum_sub_distrib]
  have each := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => inverse_line (i := i) hH hx (ξ k) v
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at each
  linear_combination (-(N.κ i)/2)*each
end Chart

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
