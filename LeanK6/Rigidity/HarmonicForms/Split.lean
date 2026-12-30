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

public import LeanK6.Rigidity.HarmonicForms.Good
public import LeanK6.Rigidity.HarmonicForms.Primitive

@[expose] public section

set_option autoImplicit false

/-! §4.1. Every representation is an iterated extension of representations
with harmonic metrics, split by flat families. An extension is split by a
smooth function which transforms by an affine action, and the function is
corrected by the solution of the equation for the maps from the quotient to
the subrepresentation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Fn
variable {a b c : ℕ}

theorem Ho.fn_add (A B : Ho a b) (v : Std a) : (A+B).fn v = A.fn v+B.fn v := rfl
theorem Ho.fn_sub (A B : Ho a b) (v : Std a) : (A-B).fn v = A.fn v-B.fn v := rfl
theorem Ho.fn_neg (A : Ho a b) (v : Std a) : (-A).fn v = -A.fn v := rfl
theorem Ho.fn_zero (v : Std a) : (0 : Ho a b).fn v = 0 := rfl
theorem Ho.fn_smul (z : ℂ) (A : Ho a b) (v : Std a) : (z • A).fn v = z • A.fn v := rfl
theorem Ho.fn_real (r : ℝ) (A : Ho a b) (v : Std a) : (r • A).fn v = r • A.fn v := rfl
theorem Ho.fn_one (v : Std a) : (Ho.one a).fn v = v := rfl
theorem Ho.map_real (A : Ho a b) (r : ℝ) (v : Std a) : A.fn (r • v) = r • A.fn v := by
  rw [← Complex.coe_smul r v,← Complex.coe_smul r (A.fn v),map_smul]
end Fn

section Split
variable {Γ : Type} [Group Γ] {n : ℕ}

/-- A representation with an invariant subspace, split by linear maps. -/
structure Split (ρ : Γ →* Module.End ℂ (Std n)) where
  a : ℕ
  b : ℕ
  ρ₁ : Γ →* Module.End ℂ (Std a)
  ρ₂ : Γ →* Module.End ℂ (Std b)
  i : Ho a n
  q : Ho n b
  ret : Ho n a
  sec : Ho b n
  ret_i : ∀ v, ret.fn (i.fn v) = v
  q_sec : ∀ v, q.fn (sec.fn v) = v
  sum : ∀ v, i.fn (ret.fn v)+sec.fn (q.fn v) = v
  move_i : ∀ g v, ρ g (i.fn v) = i.fn (ρ₁ g v)
  move_q : ∀ g v, q.fn (ρ g v) = ρ₂ g (q.fn v)

variable {ρ : Γ →* Module.End ℂ (Std n)}

namespace Split
variable (S : Split ρ)

theorem q_i (v : Std S.a) : S.q.fn (S.i.fn v) = 0 := by
  have h := congrArg S.q.fn (S.sum (S.i.fn v))
  rw [map_add,S.ret_i,S.q_sec] at h
  exact add_eq_right.mp h

theorem ret_sec (v : Std S.b) : S.ret.fn (S.sec.fn v) = 0 := by
  have h := congrArg S.ret.fn (S.sum (S.sec.fn v))
  rw [map_add,S.ret_i,S.q_sec] at h
  exact add_eq_right.mp h

theorem i_ret (v : Std n) : S.i.fn (S.ret.fn v) = v-S.sec.fn (S.q.fn v) :=
  eq_sub_of_add_eq (S.sum v)

/-- The cocycle of the extension. -/
def z (g : Γ) : Ho S.b S.a :=
  mulL S.b n S.a S.ret (mulL S.b n n (oph ρ g) (mulL S.b S.b n S.sec (oph S.ρ₂ g⁻¹)))

theorem z_fn (g : Γ) (v : Std S.b) : (S.z g).fn v = S.ret.fn (ρ g (S.sec.fn (S.ρ₂ g⁻¹ v))) := rfl

theorem inv_apply {m : ℕ} (σ : Γ →* Module.End ℂ (Std m)) (g : Γ) (v : Std m) :
    σ g⁻¹ (σ g v) = v := by
  change (σ g⁻¹*σ g) v = v
  rw [← map_mul,inv_mul_cancel,map_one]; rfl

theorem inv_apply' {m : ℕ} (σ : Γ →* Module.End ℂ (Std m)) (g : Γ) (v : Std m) :
    σ g (σ g⁻¹ v) = v := by
  change (σ g*σ g⁻¹) v = v
  rw [← map_mul,mul_inv_cancel,map_one]; rfl

theorem mul_apply {m : ℕ} (σ : Γ →* Module.End ℂ (Std m)) (g h : Γ) (v : Std m) :
    σ (g*h) v = σ g (σ h v) := by rw [map_mul]; rfl

theorem act_fn {a b : ℕ} (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) (g : Γ)
    (A : Ho a b) (v : Std a) : (homAct ρ₁ ρ₂ g A).fn v = ρ₂ g (A.fn (ρ₁ g⁻¹ v)) := rfl

theorem z_mul (g h : Γ) : S.z (g*h) = homAct S.ρ₂ S.ρ₁ g (S.z h)+S.z g := Ho.ext fun v => by
  rw [Ho.fn_add,act_fn,S.z_fn,S.z_fn,S.z_fn,mul_inv_rev,mul_apply,mul_apply]
  set w := S.ρ₂ g⁻¹ v
  set x := ρ h (S.sec.fn (S.ρ₂ h⁻¹ w)) with hx
  have e : S.q.fn x = w := by rw [hx,S.move_q,S.q_sec,inv_apply']
  have d := S.sum x
  rw [e] at d
  conv_lhs => rw [← d]
  rw [map_add,map_add,S.move_i,S.ret_i]
end Split

/-- An invariant subspace gives a splitting by linear maps. -/
theorem exists_split (W : Submodule ℂ (Std n)) (hW : ∀ g x, x ∈ W → ρ g x ∈ W) :
    ∃ S : Split ρ, (∀ x, x ∈ W ↔ S.q.fn x = 0) ∧ S.a = finrank ℂ W ∧ S.a+S.b = n := by
  obtain ⟨U,c⟩ := W.exists_isCompl
  let φ := Submodule.prodEquivOfIsCompl W U c
  let eW : W ≃ₗ[ℂ] Std (finrank ℂ W) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let eU : U ≃ₗ[ℂ] Std (finrank ℂ U) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let i : Std (finrank ℂ W) →ₗ[ℂ] Std n := W.subtype ∘ₗ eW.symm.toLinearMap
  let sec : Std (finrank ℂ U) →ₗ[ℂ] Std n := U.subtype ∘ₗ eU.symm.toLinearMap
  let ret : Std n →ₗ[ℂ] Std (finrank ℂ W) := eW.toLinearMap ∘ₗ LinearMap.fst ℂ W U ∘ₗ
    φ.symm.toLinearMap
  let q : Std n →ₗ[ℂ] Std (finrank ℂ U) := eU.toLinearMap ∘ₗ LinearMap.snd ℂ W U ∘ₗ
    φ.symm.toLinearMap
  have φ₁ : ∀ w : W, φ.symm w.1 = (w,0) := fun w => by
    rw [LinearEquiv.symm_apply_eq]
    exact (by rw [Submodule.coe_prodEquivOfIsCompl']; exact (add_zero _).symm)
  have φ₂ : ∀ u : U, φ.symm u.1 = (0,u) := fun u => by
    rw [LinearEquiv.symm_apply_eq]
    exact (by rw [Submodule.coe_prodEquivOfIsCompl']; exact (zero_add _).symm)
  have ri : ∀ v, ret (i v) = v := fun v => by
    change eW (φ.symm (eW.symm v).1).1 = v
    rw [φ₁]; exact eW.apply_symm_apply v
  have qi : ∀ v, q (i v) = 0 := fun v => by
    change eU (φ.symm (eW.symm v).1).2 = 0
    rw [φ₁]; exact map_zero eU
  have qs : ∀ v, q (sec v) = v := fun v => by
    change eU (φ.symm (eU.symm v).1).2 = v
    rw [φ₂]; exact eU.apply_symm_apply v
  have rs : ∀ v, ret (sec v) = 0 := fun v => by
    change eW (φ.symm (eU.symm v).1).1 = 0
    rw [φ₂]; exact map_zero eW
  have sum : ∀ v, i (ret v)+sec (q v) = v := fun v => by
    change (eW.symm (eW (φ.symm v).1)).1+(eU.symm (eU (φ.symm v).2)).1 = v
    rw [eW.symm_apply_apply,eU.symm_apply_apply,← Submodule.coe_prodEquivOfIsCompl']
    exact φ.apply_symm_apply v
  have qW : ∀ x, x ∈ W ↔ q x = 0 := fun x => by
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have : x = i (eW ⟨x,h⟩) := by
        change x = (eW.symm (eW ⟨x,h⟩)).1
        rw [eW.symm_apply_apply]
      rw [this]; exact qi _
    · have := sum x
      rw [h,map_zero,add_zero] at this
      rw [← this]
      exact (eW.symm (ret x)).2
  have stable : ∀ g v, q (ρ g (i v)) = 0 := fun g v =>
    (qW _).mp (hW g _ (eW.symm v).2)
  have dec : ∀ g x, ret (ρ g x) = ret (ρ g (i (ret x)))+ret (ρ g (sec (q x))) := fun g x => by
    conv_lhs => rw [← sum x]
    rw [map_add,map_add]
  have move_i : ∀ g v, ρ g (i v) = i (ret (ρ g (i v))) := fun g v => by
    have := sum (ρ g (i v))
    rw [stable,map_zero,add_zero] at this
    exact this.symm
  have move_q : ∀ g v, q (ρ g v) = q (ρ g (sec (q v))) := fun g v => by
    conv_lhs => rw [← sum v]
    rw [map_add,map_add,stable,zero_add]
  let ρ₁ : Γ →* Module.End ℂ (Std (finrank ℂ W)) := {
    toFun := fun g => ret ∘ₗ ρ g ∘ₗ i
    map_one' := LinearMap.ext fun v => by
      change ret (ρ 1 (i v)) = v
      rw [map_one]; exact ri v
    map_mul' := fun g h => LinearMap.ext fun v => by
      change ret (ρ (g*h) (i v)) = ret (ρ g (i (ret (ρ h (i v)))))
      rw [← move_i,Split.mul_apply] }
  let ρ₂ : Γ →* Module.End ℂ (Std (finrank ℂ U)) := {
    toFun := fun g => q ∘ₗ ρ g ∘ₗ sec
    map_one' := LinearMap.ext fun v => by
      change q (ρ 1 (sec v)) = v
      rw [map_one]; exact qs v
    map_mul' := fun g h => LinearMap.ext fun v => by
      change q (ρ (g*h) (sec v)) = q (ρ g (sec (q (ρ h (sec v)))))
      rw [← move_q,Split.mul_apply] }
  refine ⟨⟨finrank ℂ W,finrank ℂ U,ρ₁,ρ₂,LinearMap.toContinuousLinearMap i,
    LinearMap.toContinuousLinearMap q,LinearMap.toContinuousLinearMap ret,
    LinearMap.toContinuousLinearMap sec,ri,qs,sum,move_i,move_q⟩,qW,rfl,?_⟩
  exact (Submodule.finrank_add_eq_of_isCompl c).trans (by simp)
end Split

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

namespace Coef
variable (C : K.Coef)

/-- The part of type (1,0) of the derivative of a function as a linear map. -/
def dl (τ : X → C.H) (p : X) (x : K.E) : K.E →L[ℝ] C.H :=
  (1/2 : ℝ) • (K.slope τ p x-C.j.comp ((K.slope τ p x).comp (turnL K.E)))+
    (C.θ p x).flip (τ (K.c p x))

theorem dl_apply (τ : X → C.H) (p : X) (x v : K.E) : C.dl τ p x v = C.d₀ τ p x v := rfl

theorem dl_smooth {τ : X → C.H} (sτ : K.Smooth τ) (p : X) :
    ContDiffOn ℝ ∞ (C.dl τ p) (ball 0 (K.r p)) :=
  contDiffOn_clm_apply.mpr fun v => dol₀_smooth isOpen_ball (C.smooth p) (sτ p) v

/-- The derivative of the part of type (1,0) is symmetric when the derivative has no curl. -/
theorem dl_closed {τ : X → C.H} (sτ : K.Smooth τ) (p : X)
    (h : ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w, C.d₁ (K.slope τ p) p x v w = 0) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v w : K.E) :
    fderiv ℝ (C.dl τ p) x v w = fderiv ℝ (C.dl τ p) x w v := by
  have e : ∀ v w, fderiv ℝ (C.dl τ p) x v w =
      fderiv ℝ (fun y => dol₀ C.j (C.θ p) (fun y => τ (K.c p y)) y w) x v := fun v w =>
    (congrArg (fun L : K.E →L[ℝ] C.H => L v) ((ContinuousLinearMap.apply ℝ C.H w).hasFDerivAt.comp x
      (has_at isOpen_ball (C.dl_smooth sτ p) hx)).fderiv).symm
  have d := dol₁_d (j := C.j) isOpen_ball (C.smooth p) (sτ p) (C.closed p) hx v w
  have z := h x hx v w
  rw [d₁] at z
  rw [e,e]
  exact (sub_eq_zero.mp (d.symm.trans z)).symm
end Coef

section Extension
variable {n : ℕ} {ρ : Γ →* Module.End ℂ (Std n)} (S : Split ρ) {ε : ℂ}
  (V₁ : K.Loc S.ρ₁) (V₂ : K.Loc S.ρ₂) {F : X → Ho S.b S.a} (sF : K.Smooth F)
  (mF : ∀ g p, F (g • p) = homAct S.ρ₂ S.ρ₁ g (F p)+S.z g)

/-- The section given by the function. -/
def secF (F : X → Ho S.b S.a) (p : X) : Ho S.b n := S.sec+mulL S.b S.a n S.i (F p)

/-- The retraction given by the function. -/
def retF (F : X → Ho S.b S.a) (p : X) : Ho n S.a := S.ret-mulL n S.b S.a (F p) S.q

include sF in
theorem secF_smooth : K.Smooth (secF S F) := fun p =>
  contDiffOn_const.add ((mulL S.b S.a n S.i).contDiff.comp_contDiffOn (sF p))

include sF in
theorem retF_smooth : K.Smooth (retF S F) := fun p =>
  contDiffOn_const.sub ((mulL n S.b S.a).flip S.q |>.contDiff.comp_contDiffOn (sF p))

include mF in
theorem secF_equiv (g : Γ) (p : X) : secF S F (g • p) = homAct S.ρ₂ ρ g (secF S F p) :=
  Ho.ext fun v => by
    rw [Split.act_fn]
    change S.sec.fn v+S.i.fn ((F (g • p)).fn v) =
      ρ g (S.sec.fn (S.ρ₂ g⁻¹ v)+S.i.fn ((F p).fn (S.ρ₂ g⁻¹ v)))
    rw [mF,Ho.fn_add,Split.act_fn,S.z_fn,map_add,map_add,S.move_i,S.i_ret,S.move_q,S.q_sec,
      Split.inv_apply']
    abel

include mF in
theorem retF_equiv (g : Γ) (p : X) : retF S F (g • p) = homAct ρ S.ρ₁ g (retF S F p) :=
  Ho.ext fun v => by
    rw [Split.act_fn]
    change S.ret.fn v-(F (g • p)).fn (S.q.fn v) =
      S.ρ₁ g (S.ret.fn (ρ g⁻¹ v)-(F p).fn (S.q.fn (ρ g⁻¹ v)))
    rw [mF,Ho.fn_add,Split.act_fn,S.z_fn,map_sub,S.move_q]
    have e : S.ret.fn v = S.ρ₁ g (S.ret.fn (ρ g⁻¹ v))+S.ret.fn (ρ g (S.sec.fn (S.ρ₂ g⁻¹
        (S.q.fn v)))) := by
      conv_lhs => rw [← Split.inv_apply' ρ g v,← S.sum (ρ g⁻¹ v)]
      rw [map_add,map_add,S.move_i,S.ret_i,S.move_q]
    rw [e]; abel

include sF in
theorem slope_secF (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    K.slope (secF S F) p x v = mulL S.b S.a n S.i (K.slope F p x v) := by
  have d := ((mulL S.b S.a n S.i).hasFDerivAt.comp x (has_at isOpen_ball (sF p) hx)).const_add S.sec
  exact congrArg (fun L : K.E →L[ℝ] Ho S.b n => L v) d.fderiv
include sF in
theorem slope_retF (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    K.slope (retF S F) p x v = -mulL n S.b S.a (K.slope F p x v) S.q := by
  have d := (((mulL n S.b S.a).flip S.q).hasFDerivAt.comp x
    (has_at isOpen_ball (sF p) hx)).const_sub S.ret
  exact congrArg (fun L : K.E →L[ℝ] Ho n S.a => L v) d.fderiv

/-- The part of type (1,0) of the derivative of the function. -/
def dlF (ε : ℂ) (V₁ : K.Loc S.ρ₁) (V₂ : K.Loc S.ρ₂) (F : X → Ho S.b S.a) (p : X) (x : K.E) :
    K.E →L[ℝ] Ho S.b S.a := (V₂.hom ε V₁).dl F p x

theorem dlF_apply (p : X) (x v : K.E) : dlF S ε V₁ V₂ F p x v =
    (1/2 : ℝ) • (K.slope F p x v-ε • K.slope F p x (turn K.E v))+
      (mulL S.b S.a S.a (V₁.form.val p x v) (F (K.c p x))-
        mulL S.b S.b S.a (F (K.c p x)) (V₂.form.val p x v)) := rfl

/-- The operators of the subrepresentation inside the representation. -/
def onI : Ho S.a S.a →L[ℝ] Ho n n := (mulL n S.a n S.i).comp ((mulL n S.a S.a).flip S.ret)

/-- The operators of the quotient inside the representation. -/
def onQ : Ho S.b S.b →L[ℝ] Ho n n := ((mulL n S.b n).flip S.q).comp (mulL S.b S.b n S.sec)

/-- The maps from the quotient to the subrepresentation inside the representation. -/
def onM : Ho S.b S.a →L[ℝ] Ho n n := (mulL n S.a n S.i).comp ((mulL n S.b S.a).flip S.q)

theorem onI_fn (A : Ho S.a S.a) (v : Std n) : (onI S A).fn v = S.i.fn (A.fn (S.ret.fn v)) := rfl
theorem onQ_fn (A : Ho S.b S.b) (v : Std n) : (onQ S A).fn v = S.sec.fn (A.fn (S.q.fn v)) := rfl
theorem onM_fn (A : Ho S.b S.a) (v : Std n) : (onM S A).fn v = S.i.fn (A.fn (S.q.fn v)) := rfl

/-- The form of the extension. -/
def valF (ε : ℂ) (V₁ : K.Loc S.ρ₁) (V₂ : K.Loc S.ρ₂) (F : X → Ho S.b S.a) (p : X) (x : K.E) :
    K.E →L[ℝ] Ho n n :=
  (onI S).comp (V₁.form.val p x)+(onQ S).comp (V₂.form.val p x)-(onM S).comp (dlF S ε V₁ V₂ F p x)

theorem valF_fn (p : X) (x v : K.E) (u : Std n) : (valF S ε V₁ V₂ F p x v).fn u =
    S.i.fn ((V₁.form.val p x v).fn (S.ret.fn u))+S.sec.fn ((V₂.form.val p x v).fn (S.q.fn u))-
      S.i.fn ((dlF S ε V₁ V₂ F p x v).fn (S.q.fn u)) := rfl

theorem dlF_fn (p : X) (x v : K.E) (u : Std S.b) : (dlF S ε V₁ V₂ F p x v).fn u =
    (1/2 : ℝ) • ((K.slope F p x v).fn u-ε • (K.slope F p x (turn K.E v)).fn u)+
      ((V₁.form.val p x v).fn ((F (K.c p x)).fn u)-(F (K.c p x)).fn ((V₂.form.val p x v).fn u)) := rfl

/-- The form in terms of the equivariant families. -/
def altF (B₁ : Ho S.a S.a) (B₂ : Ho S.b S.b) (r : Ho n S.a) (s : Ho S.b n) (D : Ho S.b n) : Ho n n :=
  mulL n S.a n S.i (mulL n S.a S.a B₁ r)+mulL n S.b n (mulL S.b S.b n s B₂) S.q-mulL n S.b n D S.q

theorem act_i (g : Γ) : homAct S.ρ₁ ρ g S.i = S.i := Ho.ext fun v => by
  rw [Split.act_fn,S.move_i,Split.inv_apply']

theorem act_q (g : Γ) : homAct ρ S.ρ₂ g S.q = S.q := Ho.ext fun v => by
  rw [Split.act_fn,S.move_q,Split.inv_apply']

theorem altF_act (g : Γ) (B₁ : Ho S.a S.a) (B₂ : Ho S.b S.b) (r : Ho n S.a) (s : Ho S.b n)
    (D : Ho S.b n) : homAct ρ ρ g (altF S B₁ B₂ r s D) = altF S (homAct S.ρ₁ S.ρ₁ g B₁)
      (homAct S.ρ₂ S.ρ₂ g B₂) (homAct ρ S.ρ₁ g r) (homAct S.ρ₂ ρ g s) (homAct S.ρ₂ ρ g D) := by
  rw [altF,altF,map_sub,map_add,homAct_comp ρ S.ρ₁ ρ,homAct_comp ρ S.ρ₁ S.ρ₁,homAct_comp ρ S.ρ₂ ρ,
    homAct_comp S.ρ₂ S.ρ₂ ρ,homAct_comp ρ S.ρ₂ ρ,act_i,act_q]

theorem homAct_smul {a b : ℕ} (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) (g : Γ)
    (z : ℂ) (A : Ho a b) : homAct ρ₁ ρ₂ g (z • A) = z • homAct ρ₁ ρ₂ g A := Ho.ext fun v => by
  rw [Split.act_fn,Ho.fn_smul,Ho.fn_smul,Split.act_fn,map_smul]

include sF in
theorem valF_alt (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    valF S ε V₁ V₂ F p x v = altF S (V₁.form.val p x v) (V₂.form.val p x v) (retF S F (K.c p x))
      (secF S F (K.c p x)) ((1/2 : ℝ) • (K.slope (secF S F) p x v-
        ε • K.slope (secF S F) p x (turn K.E v))) := Ho.ext fun u => by
  rw [slope_secF S sF p hx,slope_secF S sF p hx,valF_fn,dlF_fn]
  change _ = S.i.fn ((V₁.form.val p x v).fn (S.ret.fn u-(F (K.c p x)).fn (S.q.fn u)))+
    (S.sec.fn ((V₂.form.val p x v).fn (S.q.fn u))+
      S.i.fn ((F (K.c p x)).fn ((V₂.form.val p x v).fn (S.q.fn u))))-
    (1/2 : ℝ) • (S.i.fn ((K.slope F p x v).fn (S.q.fn u))-
      ε • S.i.fn ((K.slope F p x (turn K.E v)).fn (S.q.fn u)))
  simp only [map_add,map_sub,Ho.map_real,map_smul]
  abel

/-- The form of the extension as a form with values in the operators. -/
def fieldF : K.Field fun g => homAct ρ ρ g where
  val := valF S ε V₁ V₂ F
  smooth p := by
    have h : ContDiffOn ℝ ∞ (dlF S ε V₁ V₂ F p) (ball 0 (K.r p)) := (V₂.hom ε V₁).dl_smooth sF p
    exact ((contDiffOn_const.clm_comp (V₁.form.smooth p)).add
      (contDiffOn_const.clm_comp (V₂.form.smooth p))).sub (contDiffOn_const.clm_comp h)
  law p q g y hy φ hφ hp e w := by
    have hs := (Affine.of_equiv (secF_smooth S sF) (secF_equiv S mF)).d.law p q g y hy φ hφ hp e
    change ∀ w, K.slope (secF S F) q y w =
      homAct S.ρ₂ ρ g (K.slope (secF S F) p (φ y) (fderiv ℝ φ y w)) at hs
    rw [valF_alt S V₁ V₂ sF q hy,valF_alt S V₁ V₂ sF p hp,altF_act,
      V₁.form.law p q g y hy φ hφ hp e,V₂.form.law p q g y hy φ hφ hp e,hs,hs,e.self_of_nhds,
      secF_equiv S mF,retF_equiv S mF,fderiv_turn hφ.self_of_nhds,map_smul,map_sub,homAct_smul]

variable (fl : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w,
  (V₂.hom ε V₁).d₁ (K.slope F p) p x v w = 0)

/-- The extension with its form. -/
def locF : K.Loc ρ where
  form := fieldF S V₁ V₂ sF mF (ε := ε)
  closed p x hx v w := by
    have h : ContDiffOn ℝ ∞ (dlF S ε V₁ V₂ F p) (ball 0 (K.r p)) := (V₂.hom ε V₁).dl_smooth sF p
    have d₁ := V₁.form.diff p hx
    have d₂ := V₂.form.diff p hx
    have d₃ := (has_at isOpen_ball h hx).differentiableAt
    have c : fderiv ℝ (dlF S ε V₁ V₂ F p) x v w = fderiv ℝ (dlF S ε V₁ V₂ F p) x w v :=
      (V₂.hom ε V₁).dl_closed sF p (fl p) hx v w
    have e : ∀ v w, fderiv ℝ (valF S ε V₁ V₂ F p) x v w = onI S (fderiv ℝ (V₁.form.val p) x v w)+
        onQ S (fderiv ℝ (V₂.form.val p) x v w)-onM S (fderiv ℝ (dlF S ε V₁ V₂ F p) x v w) :=
      fun v w => by
        have a := ((comp_diff (onI S) d₁).hasFDerivAt.fun_add
          (comp_diff (onQ S) d₂).hasFDerivAt).fun_sub (comp_diff (onM S) d₃).hasFDerivAt
        have b := congrArg (fun L : K.E →L[ℝ] K.E →L[ℝ] Ho n n => L v w) a.fderiv
        beta_reduce at b
        rw [sub_apply,sub_apply,add_apply,add_apply,comp_deriv _ d₁,comp_deriv _ d₂,
          comp_deriv _ d₃] at b
        exact b
    change fderiv ℝ (valF S ε V₁ V₂ F p) x v w = fderiv ℝ (valF S ε V₁ V₂ F p) x w v
    rw [e,e,c,V₁.closed p x hx v w,V₂.closed p x hx v w]

/-- The inclusion of the subrepresentation is flat. -/
def arrowI : Arrow ε V₁ (locF S V₁ V₂ sF mF fl) where
  t _ := S.i
  smooth _ := contDiffOn_const
  equiv g _ := (act_i S g).symm
  flat p x hx v := by
    have s : K.slope (fun _ : X => S.i) p x = 0 := fderiv_const_apply _
    rw [s]
    refine Ho.ext fun u => ?_
    change (1/2 : ℝ) • ((0 : Std n)-ε • (0 : Std n))+((valF S ε V₁ V₂ F p x v).fn (S.i.fn u)-
      S.i.fn ((V₁.form.val p x v).fn u)) = 0
    rw [valF_fn,S.ret_i,S.q_i]
    simp only [map_zero,add_zero,sub_zero,sub_self,smul_zero]

/-- The projection to the quotient is flat. -/
def arrowQ : Arrow ε (locF S V₁ V₂ sF mF fl) V₂ where
  t _ := S.q
  smooth _ := contDiffOn_const
  equiv g _ := (act_q S g).symm
  flat p x hx v := by
    have s : K.slope (fun _ : X => S.q) p x = 0 := fderiv_const_apply _
    rw [s]
    refine Ho.ext fun u => ?_
    change (1/2 : ℝ) • ((0 : Std S.b)-ε • (0 : Std S.b))+((V₂.form.val p x v).fn (S.q.fn u)-
      S.q.fn ((valF S ε V₁ V₂ F p x v).fn u)) = 0
    rw [valF_fn,map_sub,map_add,S.q_i,S.q_i,S.q_sec]
    simp only [zero_add,sub_zero,sub_self,smul_zero]

/-- The section is flat. -/
def arrowS : Arrow ε V₂ (locF S V₁ V₂ sF mF fl) where
  t := secF S F
  smooth := secF_smooth S sF
  equiv := secF_equiv S mF
  flat p x hx v := by
    rw [slope_secF S sF p hx,slope_secF S sF p hx]
    refine Ho.ext fun u => ?_
    have h₁ : S.ret.fn (S.sec.fn u+S.i.fn ((F (K.c p x)).fn u)) = (F (K.c p x)).fn u := by
      rw [map_add,S.ret_sec,S.ret_i,zero_add]
    have h₂ : S.q.fn (S.sec.fn u+S.i.fn ((F (K.c p x)).fn u)) = u := by
      rw [map_add,S.q_sec,S.q_i,add_zero]
    change (1/2 : ℝ) • (S.i.fn ((K.slope F p x v).fn u)-
      ε • S.i.fn ((K.slope F p x (turn K.E v)).fn u))+
        ((valF S ε V₁ V₂ F p x v).fn (S.sec.fn u+S.i.fn ((F (K.c p x)).fn u))-
          (S.sec.fn ((V₂.form.val p x v).fn u)+
            S.i.fn ((F (K.c p x)).fn ((V₂.form.val p x v).fn u)))) = 0
    rw [valF_fn,h₁,h₂,dlF_fn]
    simp only [map_add,map_sub,Ho.map_real,map_smul]
    abel

/-- The retraction is flat. -/
def arrowR : Arrow ε (locF S V₁ V₂ sF mF fl) V₁ where
  t := retF S F
  smooth := retF_smooth S sF
  equiv := retF_equiv S mF
  flat p x hx v := by
    rw [slope_retF S sF p hx,slope_retF S sF p hx]
    refine Ho.ext fun u => ?_
    have h₁ : S.ret.fn ((valF S ε V₁ V₂ F p x v).fn u) = (V₁.form.val p x v).fn (S.ret.fn u)-
        (dlF S ε V₁ V₂ F p x v).fn (S.q.fn u) := by
      rw [valF_fn,map_sub,map_add,S.ret_i,S.ret_i,S.ret_sec,add_zero]
    have h₂ : S.q.fn ((valF S ε V₁ V₂ F p x v).fn u) = (V₂.form.val p x v).fn (S.q.fn u) := by
      rw [valF_fn,map_sub,map_add,S.q_i,S.q_i,S.q_sec,zero_add,sub_zero]
    change (1/2 : ℝ) • (-(K.slope F p x v).fn (S.q.fn u)-
      ε • -(K.slope F p x (turn K.E v)).fn (S.q.fn u))+
        ((V₁.form.val p x v).fn (S.ret.fn u-(F (K.c p x)).fn (S.q.fn u))-
          (S.ret.fn ((valF S ε V₁ V₂ F p x v).fn u)-
            (F (K.c p x)).fn (S.q.fn ((valF S ε V₁ V₂ F p x v).fn u)))) = 0
    rw [h₁,h₂,dlF_fn,map_sub,smul_neg]
    module

/-- Iterated extensions are closed under extensions. -/
theorem good_extension (g₁ : Good K ε V₁) (g₂ : Good K ε V₂) :
    Good K ε (locF S V₁ V₂ sF mF fl) := by
  refine Good.ext V₁ _ V₂ (arrowI S V₁ V₂ sF mF fl) (arrowQ S V₁ V₂ sF mF fl)
    (arrowS S V₁ V₂ sF mF fl) (arrowR S V₁ V₂ sF mF fl) S.i (fun _ => rfl) S.q (fun _ => rfl)
    (fun p => Ho.ext fun u => ?_) (fun p => Ho.ext fun u => ?_) (fun p => Ho.ext fun u => ?_) g₁ g₂
  · change S.ret.fn (S.i.fn u)-(F p).fn (S.q.fn (S.i.fn u)) = u
    rw [S.ret_i,S.q_i,map_zero,sub_zero]
  · change S.q.fn (S.sec.fn u+S.i.fn ((F p).fn u)) = u
    rw [map_add,S.q_sec,S.q_i,add_zero]
  · change S.i.fn (S.ret.fn u-(F p).fn (S.q.fn u))+
      (S.sec.fn (S.q.fn u)+S.i.fn ((F p).fn (S.q.fn u))) = u
    rw [map_sub,S.i_ret]; abel
end Extension

/-- A smooth function which transforms by the affine action of a cocycle. -/
theorem exists_cocycle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (σ : Γ →* (V →L[ℝ] V)) {z : Γ → V} (hz : ∀ g h, z (g*h) = σ g (z h)+z g) :
    ∃ F : X → V, K.Smooth F ∧ ∀ g p, F (g • p) = σ g (F p)+z g := by
  obtain ⟨s⟩ := K.exists_scale
  obtain ⟨G,hG⟩ := s.net.exists_affine σ hz
  have sG := (s.mem_sect.mp G.2).1
  refine ⟨fun p => (G.1 p).1,sG.map (ContinuousLinearMap.fst ℝ V ℝ),fun g p => ?_⟩
  have := congrArg Prod.fst (G.2.2 g p)
  rw [lifted_apply,hG,one_smul] at this
  exact this

section Correct
variable {n : ℕ} {ρ : Γ →* Module.End ℂ (Std n)} (S : Split ρ) {ε : ℂ}

/-- The function of a splitting whose derivative has part of type (1,0) without curl. -/
theorem exists_function [Nonempty X] (hε : ε*ε = -1) {V₁ : K.Loc S.ρ₁} {V₂ : K.Loc S.ρ₂}
    (g₁ : Good K ε V₁) (g₂ : Good K ε V₂) : ∃ F : X → Ho S.b S.a, K.Smooth F ∧
      (∀ g p, F (g • p) = homAct S.ρ₂ S.ρ₁ g (F p)+S.z g) ∧
        ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w, (V₂.hom ε V₁).d₁ (K.slope F p) p x v w = 0 := by
  obtain ⟨F₀,s₀,m₀⟩ := K.exists_cocycle (homAct S.ρ₂ S.ρ₁) S.z_mul
  have a₀ : K.Affine (homAct S.ρ₂ S.ρ₁) F₀ := ⟨s₀,fun g => ⟨S.z g,m₀ g⟩⟩
  have key : ∃ v : X → Ho S.b S.a, K.Smooth v ∧ (∀ g p, v (g • p) = homAct S.ρ₂ S.ρ₁ g (v p)) ∧
      ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ a c,
        (V₂.hom ε V₁).d₁ (fun y => a₀.d.val p y-K.slope v p y) p x a c = 0 :=
    (g₂.nice hε g₁).l1 a₀.d fun p x hx => (V₂.hom ε V₁).shut_slope s₀ p hx
  obtain ⟨v,sv,ev,b⟩ := key
  have sF : K.Smooth fun p => F₀ p-v p := fun p => (s₀ p).sub (sv p)
  refine ⟨fun p => F₀ p-v p,sF,fun g p => ?_,fun p x hx a c => ?_⟩
  · beta_reduce
    rw [m₀,ev,map_sub]; abel
  · refine Eq.trans ?_ (b p x hx a c)
    exact dol₁_congr isOpen_ball (fun y hy => Coef.slope_sub s₀ sv p hy) hx a c
end Correct
end ClosedHermitianForm
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
