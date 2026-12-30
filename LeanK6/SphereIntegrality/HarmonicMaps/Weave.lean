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

public import LeanK6.SphereIntegrality.HarmonicMaps.Fine

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The family of sheets of an equivariant harmonic map

`EMap.sheets` is the `SheetMap` of an equivariant harmonic map, so its sheets
are pluriharmonic at all points (`EMap.pluri`). -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K]
  {n : ℕ} {W : Type} [AddCommGroup W] [Module K W]

theorem lapl_near {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : E → E →L[ℝ] E} {f g : E → V} {y : E} (e : f =ᶠ[𝓝 y] g) (h : ∀ᶠ z in 𝓝 y, lapl a g z = 0) : ∀ᶠ z in 𝓝 y, lapl a f z = 0 := by
  filter_upwards [e.eventually_nhds,h] with z h₁ h₂
  rw [lapl,hess_congr h₁]; exact h₂

theorem lapl_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {a : E → E →L[ℝ] E} {y : E} {ι : Type} (s : Finset ι)
    {f : ι → E → ℝ} (sf : ∀ i, ContDiffAt ℝ ∞ (f i) y) (h : ∀ i, ∀ᶠ z in 𝓝 y, lapl a (f i) z = 0) :
    ∀ᶠ z in 𝓝 y, lapl a (fun z => ∑ i ∈ s, f i z) z = 0 := by
  have c : ∀ i ∈ s, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 (f i) z ∧ lapl a (f i) z = 0 := fun i _ => (((sf i).of_le two_inf).eventually two_finite).and (h i)
  filter_upwards [(Filter.eventually_all_finset s).mpr c,((Filter.eventually_all_finset s).mpr c).eventually_nhds] with z hz nz
  have e : fderiv ℝ (fun z => ∑ i ∈ s, f i z) =ᶠ[𝓝 z] fun z => ∑ i ∈ s, fderiv ℝ (f i) z := nz.mono fun x hx =>
    (HasFDerivAt.fun_sum fun i hi => ((hx i hi).1.differentiableAt (by simp)).hasFDerivAt).fderiv
  have H : hess (fun z => ∑ i ∈ s, f i z) z = ∑ i ∈ s, hess (f i) z := by
    rw [hess,e.fderiv_eq]
    exact (HasFDerivAt.fun_sum fun i hi => hess_deriv (hz i hi).1).fderiv
  rw [lapl,H,tr₂]
  simp_rw [_root_.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => (hz i hi).2

/-- A change of coordinates between two charts is invertible to first order. -/
theorem change_onto (A : ClosedHermitianForm Γ X) {p q : X} {g : Γ} {y : A.E} {φ : A.E → A.E} (hy : y ∈ ball (0 : A.E) (A.r q))
    (hφ : ContDiffAt ℂ ∞ φ y) (hp : φ y ∈ ball (0 : A.E) (A.r p)) (e : ∀ᶠ z in 𝓝 y, A.c q z = g • A.c p (φ z)) (v : A.E) :
    ∃ u, fderiv ℝ φ y u = v := by
  have inj : Function.Injective (A.a p (φ y)).toLinearMap := (injective_iff_map_eq_zero _).mpr fun u hu => by
    by_contra n
    have := A.posdef p _ hp u n
    change A.a p (φ y) u = 0 at hu
    rw [hu,inner_zero_left] at this
    exact lt_irrefl _ this
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj v
  refine ⟨A.a q y (ContinuousLinearMap.adjoint (fderiv ℂ φ y) u),?_⟩
  rw [(fderiv_holo (hφ.of_le two_inf)).self_of_nhds,← hu]
  change _ = A.a p (φ y) u
  rw [A.metric_law hy hφ hp e]; rfl

namespace EMap
variable {A : ClosedHermitianForm Γ X} {ρ : Γ →* End K W} [MeasurableSpace A.E] [BorelSpace A.E] (U : EMap A n ρ)

/-- The local form at a point of a chart. -/
theorem form [Nontrivial A.E] (p : X) {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) :
    ∃ F : Form (fun z => U.u (A.c p z)) y, ∀ a, ∀ᶠ z in 𝓝 y, lapl (fun z => re (A.a p z)) (F.S a) z = 0 := by
  obtain ⟨F,hF⟩ := U.centre_form (A.c p y)
  have h0 : (0 : A.E) ∈ ball 0 (A.r (A.c p y)) := mem_ball_self (A.pos _)
  obtain ⟨φ,O,oO,yO,sO,φy,sφ,mφ,eq,-⟩ := A.change (A.c p y) p 1 0 h0 y hy (by rw [A.centre,one_smul])
  have nO := oO.mem_nhds yO
  have hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z := mem_of_superset nO fun z hz => sφ.contDiffAt (oO.mem_nhds hz)
  have e : (fun z => U.u (A.c (A.c p y) (φ z))) =ᶠ[𝓝 y] fun z => U.u (A.c p z) := mem_of_superset nO fun z hz => by
    change U.u _ = U.u _
    rw [eq z hz,one_smul]
  refine ⟨(F.pull (hφ.self_of_nhds.restrict_scalars ℝ) φy).congr e,fun a => lapl_near (Form.congr_S _ e a) ?_⟩
  exact lapl_move A (p := A.c p y) (g := 1) hy hφ (by rw [φy]; exact h0) (mem_of_superset nO eq) (Q := F.S a) (by rw [φy]; exact F.smooth a) (by rw [φy]; exact hF a)

/-- The sheets at a point of a chart, with the equation. -/
def At (p : X) (y : A.E) (D : Sheets A.E) : Prop := D.At (fun z => U.u (A.c p z)) y ∧ ∀ l, ∀ᶠ z in 𝓝 y, lapl (fun z => re (A.a p z)) (D.Q l) z = 0

/-- The action of an element of the group as an isomorphism. -/
def gl (ρ : Γ →* End K W) (g : Γ) : W ≃ₗ[K] W := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
  (by change ρ g*ρ g⁻¹ = 1; rw [← map_mul,mul_inv_cancel,map_one]) (by change ρ g⁻¹*ρ g = 1; rw [← map_mul,inv_mul_cancel,map_one])

theorem u_act (g : Γ) (x : X) : U.u (g • x) = Bld.act (gl ρ g) (U.u x) := Subtype.ext (funext fun v => by
  change _ = (U.u x).val (ρ g⁻¹ v)
  rw [← U.equi g x]
  refine congrArg (U.u (g • x)).val (?_ : v = (ρ g*ρ g⁻¹) v)
  rw [← map_mul,mul_inv_cancel,map_one]; rfl)

/-- The weights at the centre of a chart are bounded by the Lipschitz constant. -/
theorem wt_bdd {Λ : ℝ} (Λ0 : 0 ≤ Λ) {p : X} (h : ∀ᶠ z in 𝓝 (0 : A.E), dist (U.u (A.c p z)) (U.u p) ≤ Λ*‖z‖) {D : Sheets A.E} (hD : D.At (fun z => U.u (A.c p z)) 0)
    (l : Fin D.k) : ‖D.wt l 0‖ ≤ Λ := by
  obtain ⟨F,f,O⟩ := hD
  obtain ⟨a,ha,na⟩ : ∃ a, f a = l ∧ F.κ a ≠ 0 := by
    by_contra no
    push Not at no
    have := O.pos l
    rw [O.mult,Finset.sum_eq_zero fun a ha => no a (Finset.mem_filter.mp ha).2] at this
    exact lt_irrefl _ this
  rw [← ha,← O.same a na]
  have κ1 : (1 : ℝ) ≤ F.κ a := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr na)
  have d := (F.diff.self_of_nhds a)
  have b : ‖fderiv ℝ (F.S a) 0‖ ≤ F.κ a*Λ := by
    refine d.le_of_lip' (by positivity) ?_
    filter_upwards [h,F.along] with z hz az
    have v := (Finset.single_le_sum (f := fun a => (F.κ a : ℝ)⁻¹*(bvol F.β (U.u (A.c p z)).val a-bvol F.β (U.u (A.c p 0)).val a)^2) (fun _ _ => by positivity) (Finset.mem_univ a)).trans
      (vol_low F.hV F.β az F.along.self_of_nhds)
    rw [A.centre] at v
    have v' : (F.S a z-F.S a 0)^2 ≤ (F.κ a*Λ*‖z‖)^2 := by
      change (bvol F.β (U.u (A.c p z)).val a-bvol F.β (U.u (A.c p 0)).val a)^2 ≤ _
      rw [A.centre]
      rw [inv_mul_le_iff₀ (by linarith)] at v
      have w := pow_le_pow_left₀ dist_nonneg hz 2
      calc _ ≤ F.κ a*dist (U.u (A.c p z)) (U.u p)^2 := v
        _ ≤ F.κ a*(Λ*‖z‖)^2 := mul_le_mul_of_nonneg_left w (by linarith)
        _ ≤ F.κ a^2*(Λ*‖z‖)^2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by ring
    rw [sub_zero,Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq v' (by positivity)
  rw [Form.wt]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [norm_inv,Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ F.κ a),inv_mul_le_iff₀ (by linarith)]
  exact b

/-- The sheets of an equivariant harmonic map. -/
def sheets [Nontrivial A.E] (n0 : 0 < n) : SheetMap A n where
  At := U.At
  ex p y hy := by
    obtain ⟨F,hF⟩ := U.form p hy
    obtain ⟨D,f,O⟩ := F.exists_sheets n0
    exact ⟨D,⟨F,f,O⟩,fun l => lapl_near (O.sum l) (lapl_sum _ F.smooth hF)⟩
  smooth h l := by obtain ⟨⟨F,f,O⟩,-⟩ := h; exact O.smooth l
  harm _ h := h.2
  pos h := by obtain ⟨⟨F,f,O⟩,-⟩ := h; exact O.pos
  card h := by
    obtain ⟨⟨F,f,O⟩,-⟩ := h
    rw [← F.card,← Finset.sum_fiberwise Finset.univ f]
    exact Finset.sum_congr rfl fun l _ => O.mult l
  inj h := by obtain ⟨⟨F,f,O⟩,-⟩ := h; exact O.inj
  refine {p y D} hy h ε ε0 := by
    have ex : ∀ᶠ x in 𝓝 y, Nonempty (Form (fun z => U.u (A.c p z)) x) := mem_of_superset (isOpen_ball.mem_nhds hy) fun x hx =>
      ⟨(U.form p hx).choose⟩
    exact (h.1.refine ex ε0).mono fun x hx D' h' => hx D' h'.1
  move {p q g y φ D} hy hφ hp e h := by
    obtain ⟨⟨F,f,O⟩,hh⟩ := h
    have rφ : ContDiffAt ℝ ∞ φ y := hφ.self_of_nhds.restrict_scalars ℝ
    have e' : (fun z => Bld.act (gl ρ g) (U.u (A.c p (φ z)))) =ᶠ[𝓝 y] fun z => U.u (A.c q z) := e.mono fun z hz => by
      beta_reduce; rw [hz,u_act]
    let F₁ := (F.pull rφ rfl).act (gl ρ g)
    let F' := F₁.congr e'
    have S : ∀ a : F.ι, F'.S a =ᶠ[𝓝 y] F.S a ∘ φ := fun a =>
      (Form.congr_S F₁ e' a).trans (.of_forall fun x => congrFun (Form.act_S (F.pull rφ rfl) (gl ρ g) a) x)
    have dF : ∀ a : F.ι, F'.wt a y = (F.wt a (φ y)).comp (fderiv ℝ φ y) := fun a => by
      have c : fderiv ℝ (F.S a ∘ φ) y = (fderiv ℝ (F.S a) (φ y)).comp (fderiv ℝ φ y) :=
        fderiv_comp y ((F.smooth a).differentiableAt (by simp)) (rφ.differentiableAt (by simp))
      exact congrArg (fun T : A.E →L[ℝ] ℝ => (F.κ a : ℝ)⁻¹•T) ((S a).fderiv_eq.trans c)
    have dD : ∀ l, (D.pull φ).wt l y = (D.wt l (φ y)).comp (fderiv ℝ φ y) := fun l => by
      change _•fderiv ℝ (D.Q l ∘ φ) y = _
      rw [fderiv_comp y ((O.smooth l).differentiableAt (by simp)) (rφ.differentiableAt (by simp))]; rfl
    refine ⟨⟨F',f,O.mult,fun l => ?_,O.pos,fun a ha => ?_,fun l l' hl => O.inj ?_⟩,fun l => lapl_move A hy hφ hp e (O.smooth l) (hh l)⟩
    · filter_upwards [rφ.continuousAt.eventually (O.sum l),eventually_all.mpr S] with z h₁ h₂
      refine h₁.trans (Finset.sum_congr rfl fun a _ => (h₂ a).symm)
    · exact (dF a).trans ((congrArg (fun T : A.E →L[ℝ] ℝ => T.comp (fderiv ℝ φ y)) (O.same a ha)).trans (dD (f a)).symm)
    · beta_reduce at hl ⊢
      rw [dD,dD] at hl
      ext v
      obtain ⟨u,rfl⟩ := change_onto A hy hφ.self_of_nhds hp e v
      exact DFunLike.congr_fun hl u
  bdd := by
    obtain ⟨Λ,Λ0,h⟩ := U.lip
    exact ⟨Λ,Λ0,fun {p D} hD l => U.wt_bdd Λ0 (h p) hD.1 l⟩

/-- The sheets of an equivariant harmonic map are pluriharmonic. -/
theorem pluri [Nontrivial A.E] (n0 : 0 < n) {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) {D : Sheets A.E} (hD : U.At p y D) (l : Fin D.k) :
    ∀ᶠ z in 𝓝 y, levi (D.Q l) z = 0 := (U.sheets n0).pluri hy hD l
end EMap
end HarmonicMaps
