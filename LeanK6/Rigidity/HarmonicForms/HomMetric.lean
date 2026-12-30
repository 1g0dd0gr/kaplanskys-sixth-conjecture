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

public import LeanK6.Rigidity.HarmonicForms.Correct
public import LeanK6.Rigidity.HarmonicForms.Reductive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

set_option autoImplicit false

/-! §4.1. The harmonic metric on the maps between two representations with
harmonic metrics, and its connection. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

open Form

section Linearise
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]

/-- The complex linear part of a real operator. -/
def clFun (A : D →L[ℝ] D) : D →ₗ[ℂ] D where
  toFun v := (1/2 : ℝ) • (A v-turn D (A (turn D v)))
  map_add' v w := by
    simp only [map_add]; module
  map_smul' c v := by
    have e : ∀ x : D, c • x = c.re • x+c.im • turn D x := fun x => by
      rw [turn_apply,← Complex.coe_smul c.re,← Complex.coe_smul c.im,smul_smul,← add_smul,
        Complex.re_add_im]
    rw [RingHom.id_apply,e v,e]
    simp only [map_add,map_smul,map_sub,turn_turn,map_neg]
    module

/-- The complex linear part as a real linear map. -/
def cl : (D →L[ℝ] D) →L[ℝ] (D →L[ℂ] D) := LinearMap.toContinuousLinearMap
  { toFun := fun A => LinearMap.toContinuousLinearMap (clFun A)
    map_add' := fun A B => ContinuousLinearMap.ext fun v => by
      change (1/2 : ℝ) • ((A v+B v)-turn D (A (turn D v)+B (turn D v))) =
        (1/2 : ℝ) • (A v-turn D (A (turn D v)))+(1/2 : ℝ) • (B v-turn D (B (turn D v)))
      rw [map_add]; module
    map_smul' := fun r A => ContinuousLinearMap.ext fun v => by
      change (1/2 : ℝ) • ((r • A v)-turn D (r • A (turn D v))) =
        r • (1/2 : ℝ) • (A v-turn D (A (turn D v)))
      rw [map_smul]; module }

theorem cl_apply (A : D →L[ℝ] D) (v : D) : cl A v = (1/2 : ℝ) • (A v-turn D (A (turn D v))) := rfl

theorem cl_of {A : D →L[ℝ] D} (h : ∀ v, A (turn D v) = turn D (A v)) (v : D) : cl A v = A v := by
  rw [cl_apply,h,turn_turn]; module

theorem cl_mul {A B : D →L[ℝ] D} (h : ∀ v, B (turn D v) = turn D (B v)) :
    cl (A*B) = (cl A).comp (cl B) := ContinuousLinearMap.ext fun v => by
  change _ = cl A (cl B v)
  rw [cl_of h,cl_apply,cl_apply]
  change (1/2 : ℝ) • (A (B v)-turn D (A (B (turn D v)))) = _
  rw [h]

theorem cl_one : cl (1 : D →L[ℝ] D) = ContinuousLinearMap.id ℂ D := ContinuousLinearMap.ext fun v =>
  cl_of (fun _ => rfl) v
end Linearise

/-- The complex linear maps between the standard spaces. -/
abbrev Hm (a b : ℕ) : Type := Std a →L[ℂ] Std b

/-- The same maps by their columns, with the square norm. -/
abbrev Hs (a b : ℕ) : Type := PiLp 2 fun _ : Fin a => Std b

section Tab
variable {a b : ℕ}

/-- The columns of a map. -/
def tabₗ : Hm a b ≃ₗ[ℂ] Hs a b where
  toFun A := WithLp.toLp 2 fun i => A (EuclideanSpace.basisFun (Fin a) ℂ i)
  map_add' A B := rfl
  map_smul' c A := rfl
  invFun x := LinearMap.toContinuousLinearMap
    ((EuclideanSpace.basisFun (Fin a) ℂ).toBasis.constr ℂ x.ofLp)
  left_inv A := by
    refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin a) ℂ).toBasis.ext
      fun i => ?_)
    change (EuclideanSpace.basisFun (Fin a) ℂ).toBasis.constr ℂ _ _ = _
    rw [Basis.constr_basis,OrthonormalBasis.coe_toBasis]; rfl
  right_inv x := by
    refine PiLp.ext fun i => ?_
    change (EuclideanSpace.basisFun (Fin a) ℂ).toBasis.constr ℂ x.ofLp
      (EuclideanSpace.basisFun (Fin a) ℂ i) = _
    rw [← OrthonormalBasis.coe_toBasis,Basis.constr_basis]

/-- The columns of a map, as a homeomorphism. -/
def tab : Hm a b ≃L[ℂ] Hs a b := tabₗ.toContinuousLinearEquiv

theorem tab_apply (A : Hm a b) (i : Fin a) : tab A i = A (EuclideanSpace.basisFun (Fin a) ℂ i) := rfl

/-- The inner product by a trace. -/
theorem tab_trace (A C : Hm a b) : Inner.inner ℂ (tab A) (tab C) = LinearMap.trace ℂ (Std a)
    ((ContinuousLinearMap.adjoint A).toLinearMap ∘ₗ C.toLinearMap) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin a) ℂ),PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Inner.inner ℂ (A _) (C _) = Inner.inner ℂ _ (ContinuousLinearMap.adjoint A (C _))
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- The inner product in any orthonormal basis. -/
theorem tab_basis {ι : Type} [Fintype ι] (u : OrthonormalBasis ι ℂ (Std a)) (A C : Hm a b) :
    ⟪tab A,tab C⟫ = ∑ k, ⟪A (u k),C (u k)⟫ := by
  rw [real_inner_eq_re_inner ℂ,tab_trace,LinearMap.trace_eq_sum_inner _ u,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change RCLike.re (Inner.inner ℂ _ (ContinuousLinearMap.adjoint A (C _))) = _
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_eq_re_inner ℂ]

theorem tab_post (S : Hm b b) (A C : Hm a b) :
    ⟪tab (S.comp A),tab C⟫ = ⟪tab A,tab ((ContinuousLinearMap.adjoint S).comp C)⟫ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,tab_trace,tab_trace]
  congr 2
  refine LinearMap.ext fun v => ?_
  change ContinuousLinearMap.adjoint (S.comp A) (C v) = ContinuousLinearMap.adjoint A
    (ContinuousLinearMap.adjoint S (C v))
  rw [ContinuousLinearMap.adjoint_comp]; rfl

theorem tab_pre (S : Hm a a) (A C : Hm a b) :
    ⟪tab (A.comp S),tab C⟫ = ⟪tab A,tab (C.comp (ContinuousLinearMap.adjoint S))⟫ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,tab_trace,tab_trace]
  congr 1
  have e₁ : (ContinuousLinearMap.adjoint (A.comp S)).toLinearMap ∘ₗ C.toLinearMap =
      (ContinuousLinearMap.adjoint S).toLinearMap *
        ((ContinuousLinearMap.adjoint A).toLinearMap ∘ₗ C.toLinearMap) := by
    rw [ContinuousLinearMap.adjoint_comp]; rfl
  rw [e₁,LinearMap.trace_mul_comm]; rfl
end Tab

section Operators
variable {a b : ℕ}

/-- Composition on the left, as an operator. -/
def post : (Std b →L[ℝ] Std b) →L[ℝ] (Hs a b →L[ℝ] Hs a b) := LinearMap.toContinuousLinearMap
  { toFun := fun T => LinearMap.toContinuousLinearMap
      { toFun := fun x => tab ((cl T).comp (tab.symm x))
        map_add' := fun x y => by rw [map_add,ContinuousLinearMap.comp_add,map_add]
        map_smul' := fun r x => by
          rw [← Complex.coe_smul r x,map_smul,ContinuousLinearMap.comp_smul,map_smul]; rfl }
    map_add' := fun T T' => ContinuousLinearMap.ext fun x => by
      change tab ((cl (T+T')).comp (tab.symm x)) = tab ((cl T).comp (tab.symm x))+
        tab ((cl T').comp (tab.symm x))
      rw [map_add,ContinuousLinearMap.add_comp,map_add]
    map_smul' := fun r T => ContinuousLinearMap.ext fun x => by
      change tab ((cl (r • T)).comp (tab.symm x)) = r • tab ((cl T).comp (tab.symm x))
      rw [map_smul cl r T,← Complex.coe_smul r (tab _),← map_smul tab]; rfl }

/-- Composition on the right, as an operator. -/
def pre : (Std a →L[ℝ] Std a) →L[ℝ] (Hs a b →L[ℝ] Hs a b) := LinearMap.toContinuousLinearMap
  { toFun := fun T => LinearMap.toContinuousLinearMap
      { toFun := fun x => tab ((tab.symm x).comp (cl T))
        map_add' := fun x y => by rw [map_add,ContinuousLinearMap.add_comp,map_add]
        map_smul' := fun r x => by
          rw [← Complex.coe_smul r x,map_smul,ContinuousLinearMap.smul_comp,map_smul]; rfl }
    map_add' := fun T T' => ContinuousLinearMap.ext fun x => by
      change tab ((tab.symm x).comp (cl (T+T'))) = tab ((tab.symm x).comp (cl T))+
        tab ((tab.symm x).comp (cl T'))
      rw [map_add,ContinuousLinearMap.comp_add,map_add]
    map_smul' := fun r T => ContinuousLinearMap.ext fun x => by
      change tab ((tab.symm x).comp (cl (r • T))) = r • tab ((tab.symm x).comp (cl T))
      rw [map_smul cl r T,← Complex.coe_smul r (tab _),← map_smul tab]
      refine congrArg tab (ContinuousLinearMap.ext fun v => ?_)
      change tab.symm x (r • cl T v) = (r : ℂ) • tab.symm x (cl T v)
      rw [← Complex.coe_smul r (cl T v),map_smul] }

theorem post_tab (T : Std b →L[ℝ] Std b) (A : Hm a b) : post T (tab A) = tab ((cl T).comp A) := by
  change tab ((cl T).comp (tab.symm (tab A))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem pre_tab (T : Std a →L[ℝ] Std a) (A : Hm a b) : pre T (tab A) = tab (A.comp (cl T)) := by
  change tab ((tab.symm (tab A)).comp (cl T)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem hs_ind {q : Hs a b → Prop} (h : ∀ A, q (tab A)) (x : Hs a b) : q x := by
  rw [← tab.apply_symm_apply x]; exact h _
end Operators

section Selfadjoint
variable {n : ℕ}

/-- A form is a selfadjoint complex operator. -/
theorem form_adjoint (B : Form (turnL (Std n))) :
    ContinuousLinearMap.adjoint (cl (op B)) = cl (op B) := ContinuousLinearMap.ext fun v => by
  refine ext_inner_right ℝ fun w => ?_
  rw [real_inner_eq_re_inner ℂ,ContinuousLinearMap.adjoint_inner_left,← real_inner_eq_re_inner ℂ,
    cl_of (comm B),cl_of (comm B),sa]

/-- A positive form has an orthonormal basis of eigenvectors. -/
theorem form_eigen {B : Form (turnL (Std n))} (h : B ∈ Pos (turnL (Std n))) :
    ∃ (u : OrthonormalBasis (Fin n) ℂ (Std n)) (l : Fin n → ℝ), (∀ k, 0 < l k) ∧
      ∀ k, cl (op B) (u k) = l k • u k := by
  have s : (cl (op B)).toLinearMap.IsSymmetric := fun v w => by
    change Inner.inner ℂ (cl (op B) v) w = Inner.inner ℂ v (cl (op B) w)
    rw [← ContinuousLinearMap.adjoint_inner_right,form_adjoint]
  have hn : finrank ℂ (Std n) = n := by simp
  have e : ∀ k, cl (op B) (s.eigenvectorBasis hn k) = s.eigenvalues hn k • s.eigenvectorBasis hn k :=
    fun k => by
      rw [← Complex.coe_smul]; exact s.apply_eigenvectorBasis hn k
  refine ⟨s.eigenvectorBasis hn,s.eigenvalues hn,fun k => ?_,e⟩
  have nz : s.eigenvectorBasis hn k ≠ 0 := (s.eigenvectorBasis hn).orthonormal.ne_zero k
  have p := h _ nz
  rw [← cl_of (comm B),e,real_inner_smul_left] at p
  exact pos_of_mul_pos_left p real_inner_self_nonneg
end Selfadjoint

section HomForm
variable {a b : ℕ}

/-- The form on the maps given by a form on the target and a form on the dual of
the source. -/
def homForm (B₂ : Form (turnL (Std b))) (B₁ : Form (turnL (Std a))) : Form (turnL (Hs a b)) :=
  Form.mk (post (op B₂)*pre (op B₁)) (fun x y => by
    revert x y
    refine hs_ind fun A => hs_ind fun C => ?_
    change ⟪post (op B₂) (pre (op B₁) (tab A)),tab C⟫ = ⟪tab A,post (op B₂) (pre (op B₁) (tab C))⟫
    rw [pre_tab,post_tab,pre_tab,post_tab,tab_post,form_adjoint,tab_pre,form_adjoint]; rfl)
  (fun x => by
    revert x
    refine hs_ind fun A => ?_
    have e : ∀ A : Hm a b, turnL (Hs a b) (tab A) = tab (Complex.I • A) := fun A =>
      (map_smul tab Complex.I A).symm
    change post (op B₂) (pre (op B₁) (turnL (Hs a b) (tab A))) =
      turnL (Hs a b) (post (op B₂) (pre (op B₁) (tab A)))
    rw [e,pre_tab,pre_tab,post_tab,post_tab,e,ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul])

theorem homForm_tab (B₂ : Form (turnL (Std b))) (B₁ : Form (turnL (Std a))) (A : Hm a b) :
    op (homForm B₂ B₁) (tab A) = tab ((cl (op B₂)).comp (A.comp (cl (op B₁)))) := by
  change post (op B₂) (pre (op B₁) (tab A)) = _
  rw [pre_tab,post_tab]

theorem homForm_pos {B₂ : Form (turnL (Std b))} {B₁ : Form (turnL (Std a))}
    (h₂ : B₂ ∈ Pos (turnL (Std b))) (h₁ : B₁ ∈ Pos (turnL (Std a))) :
    homForm B₂ B₁ ∈ Pos (turnL (Hs a b)) := by
  refine hs_ind fun A nz => ?_
  obtain ⟨u,l,pl,eu⟩ := form_eigen h₁
  rw [homForm_tab,tab_basis u]
  have e : ∀ k, ⟪((cl (op B₂)).comp (A.comp (cl (op B₁)))) (u k),A (u k)⟫ =
      l k*⟪op B₂ (A (u k)),A (u k)⟫ := fun k => by
    change ⟪cl (op B₂) (A (cl (op B₁) (u k))),A (u k)⟫ = _
    rw [eu,cl_of (comm B₂),← Complex.coe_smul (l k),map_smul,Complex.coe_smul,map_smul,
      real_inner_smul_left]
  rw [Finset.sum_congr rfl fun k _ => e k]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (pl k).le (Pos.nonneg h₂ _)) ?_
  by_contra no
  push Not at no
  refine nz ?_
  have z : ∀ k, A (u k) = 0 := fun k => by
    by_contra nk
    exact (no k (Finset.mem_univ k)).not_gt (mul_pos (pl k) (h₂ _ nk))
  have : A = 0 := ContinuousLinearMap.coe_injective (u.toBasis.ext fun k => by
    rw [OrthonormalBasis.coe_toBasis]; exact z k)
  rw [this,map_zero]

theorem homForm_eq (B₂ : Form (turnL (Std b))) (B₁ : Form (turnL (Std a))) :
    homForm B₂ B₁ = proj (turnL (Hs a b)) (post (op B₂)*pre (op B₁)) := (proj_op _).symm
end HomForm

section Rep
variable {Γ : Type} [Group Γ] {a b : ℕ}

/-- The operators of a representation. -/
def opr {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) : Hm n n := LinearMap.toContinuousLinearMap (ρ g)

theorem opr_apply {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) (v : Std n) : opr ρ g v = ρ g v := rfl

theorem opr_one {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) : opr ρ 1 = ContinuousLinearMap.id ℂ (Std n) :=
  ContinuousLinearMap.ext fun v => by rw [opr_apply,map_one]; rfl

theorem opr_mul {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g h : Γ) :
    opr ρ (g*h) = (opr ρ g).comp (opr ρ h) :=
  ContinuousLinearMap.ext fun v => by rw [opr_apply,map_mul]; rfl

/-- The representation on the maps between two representations. -/
def homRep (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) :
    Γ →* Module.End ℂ (Hm a b) where
  toFun g := {
    toFun := fun A => (opr ρ₂ g).comp (A.comp (opr ρ₁ g⁻¹))
    map_add' := fun A B => by rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
    map_smul' := fun c A => by
      rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]; rfl }
  map_one' := LinearMap.ext fun A => by
    change (opr ρ₂ 1).comp (A.comp (opr ρ₁ 1⁻¹)) = A
    rw [inv_one,opr_one,opr_one]; rfl
  map_mul' g h := LinearMap.ext fun A => by
    change (opr ρ₂ (g*h)).comp (A.comp (opr ρ₁ (g*h)⁻¹)) =
      (opr ρ₂ g).comp (((opr ρ₂ h).comp (A.comp (opr ρ₁ h⁻¹))).comp (opr ρ₁ g⁻¹))
    rw [mul_inv_rev,opr_mul,opr_mul]; rfl

theorem homRep_apply (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) (g : Γ)
    (A : Hm a b) : homRep ρ₁ ρ₂ g A = (opr ρ₂ g).comp (A.comp (opr ρ₁ g⁻¹)) := rfl

/-- The representation on the columns. -/
def homPair (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) :
    Pair Γ (turnL (Hs a b)) := cpx (moved (homRep ρ₁ ρ₂) tabₗ)

theorem homPair_tab (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) (g : Γ)
    (A : Hm a b) : (homPair ρ₁ ρ₂).ρ g (tab A) = tab (homRep ρ₁ ρ₂ g A) :=
  (moved_apply (homRep ρ₁ ρ₂) tabₗ g A).symm

theorem twist_cl {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) (B : Form (turnL (Std n))) :
    cl (op ((cpx ρ).twist g B)) =
      (ContinuousLinearMap.adjoint (opr ρ g⁻¹)).comp ((cl (op B)).comp (opr ρ g⁻¹)) :=
  ContinuousLinearMap.ext fun v => by
    refine ext_inner_right ℝ fun w => ?_
    rw [cl_of (comm _),Pair.twist_form]
    change _ = ⟪ContinuousLinearMap.adjoint (opr ρ g⁻¹) (cl (op B) (opr ρ g⁻¹ v)),w⟫
    rw [real_inner_eq_re_inner ℂ (ContinuousLinearMap.adjoint (opr ρ g⁻¹) _),
      ContinuousLinearMap.adjoint_inner_left,← real_inner_eq_re_inner ℂ,cl_of (comm B)]
    rfl

theorem twist_cl_inv {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) {B : Form (turnL (Std n))}
    (h : B ∈ Pos (turnL (Std n))) : cl (op (Form.inv ((cpx ρ).twist g B))) =
      (opr ρ g).comp ((cl (op (Form.inv B))).comp (ContinuousLinearMap.adjoint (opr ρ g))) :=
  ContinuousLinearMap.ext fun v => by
    rw [← Pair.twist_inv _ g h,cl_of (comm _),Pair.twist_apply]
    change ρ g (op (Form.inv B) (ContinuousLinearMap.adjoint (reals ρ g⁻¹⁻¹) v)) =
      ρ g (cl (op (Form.inv B)) (ContinuousLinearMap.adjoint (opr ρ g) v))
    rw [cl_of (comm _),inv_inv]
    congr 2
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_eq_re_inner ℂ
      (ContinuousLinearMap.adjoint (opr ρ g) v),ContinuousLinearMap.adjoint_inner_left,
      ← real_inner_eq_re_inner ℂ]
    rfl

/-- The form on the maps moves with the representations. -/
theorem homForm_twist (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) (g : Γ)
    (B₂ : Form (turnL (Std b))) {B₁ : Form (turnL (Std a))} (h₁ : B₁ ∈ Pos (turnL (Std a))) :
    homForm ((cpx ρ₂).twist g B₂) (Form.inv ((cpx ρ₁).twist g B₁)) =
      (homPair ρ₁ ρ₂).twist g (homForm B₂ (Form.inv B₁)) := by
  refine ext_form (hs_ind fun A => ?_)
  rw [Pair.twist_form,homPair_tab,homForm_tab,homForm_tab,twist_cl,twist_cl_inv _ _ h₁,homRep_apply,
    inv_inv]
  set R := opr ρ₂ g⁻¹
  set U := opr ρ₁ g
  set S := cl (op (Form.inv B₁))
  set T := cl (op B₂)
  have e₁ : (((ContinuousLinearMap.adjoint R).comp (T.comp R)).comp (A.comp
      (U.comp (S.comp (ContinuousLinearMap.adjoint U))))) =
      (ContinuousLinearMap.adjoint R).comp ((T.comp (R.comp (A.comp (U.comp S)))).comp
        (ContinuousLinearMap.adjoint U)) := rfl
  rw [e₁,tab_post,ContinuousLinearMap.adjoint_adjoint,tab_pre,ContinuousLinearMap.adjoint_adjoint]
  rfl
end Rep

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

section Commute
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J}

/-- The connection commutes with the complex structure. -/
theorem Metric.conn_comm (M : K.Metric P) (p : X) (x v : K.E) (a : E) :
    M.conn.val p x v (J a) = J (M.conn.val p x v a) := by
  change op (inv (M.chart p x)) (op (fderiv ℝ (M.chart p) x v) (J a)) =
    J (op (inv (M.chart p x)) (op (fderiv ℝ (M.chart p) x v) a))
  rw [Form.comm,Form.comm]
end Commute

variable {a b : ℕ} {ρ₁ : Γ →* Module.End ℂ (Std a)} {ρ₂ : Γ →* Module.End ℂ (Std b)}
  (M₁ : K.Metric (cpx ρ₁)) (M₂ : K.Metric (cpx ρ₂))

/-- The metric on the maps between two representations. -/
def homMetric : K.Metric (homPair ρ₁ ρ₂) where
  H p := homForm (M₂.H p) (inv (M₁.H p))
  smooth p := by
    have h₂ : ContDiffOn ℝ ∞ (fun x => post (a := a) (op (M₂.H (K.c p x)))) (ball 0 (K.r p)) :=
      (post (a := a) (b := b)).contDiff.comp_contDiffOn (op_smooth.comp_contDiffOn (M₂.smooth p))
    have h₁ : ContDiffOn ℝ ∞ (fun x => pre (b := b) (op (inv (M₁.H (K.c p x))))) (ball 0 (K.r p)) :=
      (pre (a := a) (b := b)).contDiff.comp_contDiffOn
        (root_smooth isOpen_ball (M₁.smooth p) fun _ _ => M₁.pos _)
    refine ((proj (turnL (Hs a b))).contDiff.comp_contDiffOn (h₂.mul h₁)).congr fun x _ => ?_
    exact homForm_eq _ _
  pos p := homForm_pos (M₂.pos p) (Pos.inv_mem (M₁.pos p))
  equiv g p := by
    rw [M₁.equiv,M₂.equiv]; exact homForm_twist ρ₁ ρ₂ g _ (M₁.pos p)

/-- The connection of the metric on the maps. -/
theorem homMetric_conn (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    (homMetric M₁ M₂).conn.val p x v = post (M₂.conn.val p x v)-pre (M₁.conn.val p x v) := by
  set M := homMetric M₁ M₂ with hM
  have s₁ : DifferentiableAt ℝ (fun y => op (inv (M₁.chart p y))) x :=
    ((root_smooth isOpen_ball (M₁.smooth p) fun _ _ => M₁.pos _).contDiffAt
      (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have s₂ : DifferentiableAt ℝ (M₂.chart p) x := (M₂.smooth.at p hx).differentiableAt (by simp)
  have s : DifferentiableAt ℝ (M.chart p) x := (M.smooth.at p hx).differentiableAt (by simp)
  have d₂ : HasFDerivAt (fun y => post (a := a) (op (M₂.chart p y))) _ x :=
    (post (a := a) (b := b)).hasFDerivAt.comp x
      ((op (J := turnL (Std b))).hasFDerivAt.comp x s₂.hasFDerivAt)
  have d₁ : HasFDerivAt (fun y => pre (b := b) (op (inv (M₁.chart p y)))) _ x :=
    (pre (a := a) (b := b)).hasFDerivAt.comp x s₁.hasFDerivAt
  have d : HasFDerivAt (fun y => op (M.chart p y)) _ x :=
    (op (J := turnL (Hs a b))).hasFDerivAt.comp x s.hasFDerivAt
  have u : op (fderiv ℝ (M.chart p) x v) = post (op (M₂.chart p x))*pre (fderiv ℝ (fun y =>
      op (inv (M₁.chart p y))) x v)+post (op (fderiv ℝ (M₂.chart p) x v))*
        pre (op (inv (M₁.chart p x))) := by
    have := congrArg (fun T : K.E →L[ℝ] (Hs a b →L[ℝ] Hs a b) => T v) (d.unique (d₂.mul' d₁))
    beta_reduce at this
    rw [add_apply,smul_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply] at this
    exact this
  have r₁ : fderiv ℝ (fun y => op (inv (M₁.chart p y))) x v =
      -(M₁.conn.val p x v*op (inv (M₁.chart p x))) :=
    root_deriv isOpen_ball (M₁.smooth p) (fun _ _ => M₁.pos _) hx v
  have r₂ : op (fderiv ℝ (M₂.chart p) x v) = op (M₂.chart p x)*M₂.conn.val p x v :=
    ContinuousLinearMap.ext fun w => (Pos.right (M₂.pos _) _).symm
  have key : op (fderiv ℝ (M.chart p) x v) =
      op (M.chart p x)*(post (M₂.conn.val p x v)-pre (M₁.conn.val p x v)) := by
    rw [u,r₁,r₂]
    refine ContinuousLinearMap.ext (hs_ind fun A => ?_)
    change post (op (M₂.chart p x)) (pre (-(M₁.conn.val p x v*op (inv (M₁.chart p x)))) (tab A))+
        post (op (M₂.chart p x)*M₂.conn.val p x v) (pre (op (inv (M₁.chart p x))) (tab A)) =
      op (homForm (M₂.chart p x) (inv (M₁.chart p x))) (post (M₂.conn.val p x v) (tab A)-
        pre (M₁.conn.val p x v) (tab A))
    rw [pre_tab,pre_tab,pre_tab,post_tab,post_tab,post_tab,← map_sub,homForm_tab,map_neg,
      cl_mul (comm (inv (M₁.chart p x))),cl_mul (M₂.conn_comm p x v),← map_add]
    refine congrArg tab (ContinuousLinearMap.ext fun w => ?_)
    set S := cl (op (inv (M₁.chart p x)))
    set T := cl (op (M₂.chart p x))
    change T (A (-(cl (M₁.conn.val p x v) (S w))))+T (cl (M₂.conn.val p x v) (A (S w))) =
      T (cl (M₂.conn.val p x v) (A (S w))-A (cl (M₁.conn.val p x v) (S w)))
    rw [map_neg,map_neg,map_sub]; abel
  refine ContinuousLinearMap.ext fun w => ?_
  change op (inv (M.chart p x)) (op (fderiv ℝ (M.chart p) x v) w) = _
  rw [key]
  exact Pos.left (M.pos _) _

/-- The derivative of the connection of the metric on the maps. -/
theorem homMetric_deriv (p : X) (v w : K.E) :
    fderiv ℝ ((homMetric M₁ M₂).conn.val p) 0 v w =
      post (fderiv ℝ (M₂.conn.val p) 0 v w)-pre (fderiv ℝ (M₁.conn.val p) 0 v w) := by
  have h0 := centre_mem (K := K) p
  have d := (ContinuousLinearMap.apply ℝ (Hs a b →L[ℝ] Hs a b) w).hasFDerivAt.comp (0 : K.E)
    ((homMetric M₁ M₂).conn.diff p h0).hasFDerivAt
  have d₁ := (pre (a := a) (b := b)).hasFDerivAt.comp (0 : K.E)
    ((ContinuousLinearMap.apply ℝ (Std a →L[ℝ] Std a) w).hasFDerivAt.comp (0 : K.E)
      (M₁.conn.diff p h0).hasFDerivAt)
  have d₂ := (post (a := a) (b := b)).hasFDerivAt.comp (0 : K.E)
    ((ContinuousLinearMap.apply ℝ (Std b →L[ℝ] Std b) w).hasFDerivAt.comp (0 : K.E)
      (M₂.conn.diff p h0).hasFDerivAt)
  have e : (fun x => (homMetric M₁ M₂).conn.val p x w) =ᶠ[𝓝 0] fun x =>
      post (M₂.conn.val p x w)-pre (M₁.conn.val p x w) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    exact homMetric_conn M₁ M₂ p hx w
  exact congrArg (fun T : K.E →L[ℝ] (Hs a b →L[ℝ] Hs a b) => T v)
    (d.unique ((d₂.fun_sub d₁).congr_of_eventuallyEq e))

/-- The metric on the maps is harmonic. -/
theorem homMetric_flat (h₁ : M₁.Flat) (h₂ : M₂.Flat) : (homMetric M₁ M₂).Flat := fun p => by
  have z₁ : ∑ k, fderiv ℝ (M₁.conn.val p) 0 (bas K.E k) (bas K.E k) = 0 := h₁ p
  have z₂ : ∑ k, fderiv ℝ (M₂.conn.val p) 0 (bas K.E k) (bas K.E k) = 0 := h₂ p
  rw [Field.flat,Finset.sum_congr rfl fun k _ => homMetric_deriv M₁ M₂ p (bas K.E k) (bas K.E k),
    Finset.sum_sub_distrib,← map_sum,← map_sum,z₁,z₂,map_zero,map_zero,sub_zero]
end ClosedHermitianForm
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
