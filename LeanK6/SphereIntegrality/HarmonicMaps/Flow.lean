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

public import LeanK6.SphereIntegrality.HarmonicMaps.Leaves
public import LeanK6.Rigidity.HarmonicForms.Sampson

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The cutoff energy and current as invariant one-forms

A `SheetMap` assigns sheets to every point of every chart. These refine the sheets at
nearby points and are compatible with changes of charts. The derivative of the cutoff
energy (`SheetMap.grad`) and the cutoff current (`SheetMap.flux`) are smooth invariant
one-forms, also at the singular points.
-/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : ℕ}

/-- The sheets in other coordinates. -/
def Sheets.pull (D : Sheets E) (φ : E → E) : Sheets E := ⟨D.k,D.m,fun l => D.Q l ∘ φ⟩

variable {D : Sheets E} {f : Fin N → Fin D.k} {δ : ℝ} {b : E → E →L[ℝ] E} {y : E}

theorem clm_at {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → E →L[ℝ] V}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun x => F x v) y) : ContDiffAt ℝ ∞ F y :=
  contDiffWithinAt_univ.mp (contDiffWithinAt_clm_apply.mpr fun v => (h v).contDiffWithinAt)

theorem levi_smooth {F : E → ℝ} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (levi F) y := by
  have a : ContDiffAt ℝ ∞ (hess F) y := (h.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  refine clm_at fun v => clm_at fun w => ?_
  exact ((a.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
    ((a.clm_apply (contDiffAt_const (c := Complex.I•v))).clm_apply (contDiffAt_const (c := Complex.I•w)))

theorem low_smooth (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (i : Fin N) : ContDiffAt ℝ ∞ (fun x => D.low f x i) y := by
  have a : ContDiffAt ℝ ∞ (fderiv ℝ (D.Q (f i))) y := (s (f i)).fderiv_right (by simp)
  exact (sharp E).contDiff.contDiffAt.comp y (a.const_smul (D.m (f i) : ℝ)⁻¹)

theorem mat_smooth (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (sb : ContDiffAt ℝ ∞ b y) :
    ContDiffAt ℝ ∞ (fun x => D.mat f (b x) x) y :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (sb.clm_apply (low_smooth s i)).inner ℝ (low_smooth s j)

theorem enr_smooth (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (sb : ContDiffAt ℝ ∞ b y) :
    ContDiffAt ℝ ∞ (fun x => D.enr f δ (b x) x) y :=
  contDiffAt_const.mul (gr_smooth.contDiffAt.comp y ((mat_smooth s sb).const_smul (δ^2)⁻¹))

theorem arg_smooth (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (sb : ContDiffAt ℝ ∞ b y) (v : E) :
    ContDiffAt ℝ ∞ (fun x => D.arg f (b x) x v) y :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (((levi_smooth (s (f i))).const_smul (D.m (f i) : ℝ)⁻¹).clm_apply contDiffAt_const).clm_apply (sb.clm_apply (low_smooth s j))

theorem cur_smooth (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (sb : ContDiffAt ℝ ∞ b y) :
    ContDiffAt ℝ ∞ (fun x => D.cur f δ (b x) x) y := by
  refine clm_at fun v => ?_
  have a : ContDiff ℝ ∞ (fderiv ℝ (gr : (Fin N → Fin N → ℝ) → ℝ)) := gr_smooth.fderiv_right (by simp)
  exact (a.contDiffAt.comp y ((mat_smooth s sb).const_smul (δ^2)⁻¹)).clm_apply (arg_smooth s sb v)

/-- The change of coordinates for the energy and the current. -/
theorem pull_same {φ : E → E} {z : E} (hφ : ContDiffAt ℂ ∞ φ z) (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) (φ z)) {a a' : E →L[ℂ] E}
    (law : a' = (fderiv ℂ φ z).comp (a.comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z)))) (f : Fin N → Fin D.k) :
    (D.pull φ).enr f δ (re a) z = D.enr f δ (re a') (φ z) ∧
      (D.pull φ).cur f δ (re a) z = (D.cur f δ (re a') (φ z)).comp (fderiv ℝ φ z) := by
  have rφ : ContDiffAt ℝ ∞ φ z := hφ.restrict_scalars ℝ
  have two : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have dφ : fderiv ℝ φ z = re (fderiv ℂ φ z) := (fderiv_holo (hφ.of_le two)).self_of_nhds
  have w : ∀ l, (D.pull φ).wt l z = (D.wt l (φ z)).comp (fderiv ℝ φ z) := fun l => by
    change _•fderiv ℝ (D.Q l ∘ φ) z = _
    rw [fderiv_comp z ((s l).differentiableAt (by simp)) (rφ.differentiableAt (by simp))]; rfl
  have lo : ∀ i, (D.pull φ).low f z i = ContinuousLinearMap.adjoint (fderiv ℝ φ z) (D.low f (φ z) i) := fun i => by
    change sharp E ((D.pull φ).wt (f i) z) = _
    refine (congrArg (sharp E) (w (f i))).trans ?_
    rw [sharp_comp]; rfl
  have b : ∀ v, fderiv ℝ φ z (re a (ContinuousLinearMap.adjoint (fderiv ℝ φ z) v)) = re a' v := fun v => by
    rw [dφ,ClosedHermitianForm.re_adjoint,law]; rfl
  have m : (D.pull φ).mat f (re a) z = D.mat f (re a') (φ z) := by
    funext i j
    change ⟪re a ((D.pull φ).low f z i),(D.pull φ).low f z j⟫ = ⟪re a' _,_⟫
    rw [lo,lo,ContinuousLinearMap.adjoint_inner_right,b]
  have t : ∀ l v x, (D.pull φ).two z l v x = D.two (φ z) l (fderiv ℝ φ z v) (fderiv ℝ φ z x) := fun l v x => by
    change _*(hess (D.Q l ∘ φ) z v x+hess (D.Q l ∘ φ) z (Complex.I•v) (Complex.I•x)) = _*(_+_)
    rw [hess_comp ((s l).of_le two) (rφ.of_le two),hess_comp ((s l).of_le two) (rφ.of_le two),hess_turn (hφ.of_le two),map_neg]
    have c : ∀ v, fderiv ℝ φ z (Complex.I•v) = Complex.I•fderiv ℝ φ z v := fun v => by
      rw [dφ]; exact map_smul (fderiv ℂ φ z) _ _
    rw [c,c]; congr 1
    change _ = hess (D.Q l) (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z x)+hess (D.Q l) (φ z) (Complex.I•fderiv ℝ φ z v) (Complex.I•fderiv ℝ φ z x)
    ring
  constructor
  · change δ^2*gr ((δ^2)⁻¹•(D.pull φ).mat f (re a) z) = _
    rw [m]; rfl
  · ext v
    change fderiv ℝ gr ((δ^2)⁻¹•(D.pull φ).mat f (re a) z) ((D.pull φ).arg f (re a) z v) =
      fderiv ℝ gr ((δ^2)⁻¹•D.mat f (re a') (φ z)) (D.arg f (re a') (φ z) (fderiv ℝ φ z v))
    rw [m]; congr 1
    funext i j
    change (D.pull φ).two z (f i) v (re a ((D.pull φ).low f z j)) = D.two (φ z) (f i) (fderiv ℝ φ z v) (re a' (D.low f (φ z) j))
    refine (t (f i) _ _).trans ?_
    rw [lo,b]
end Local

variable {Γ X : Type} [Group Γ] [MulAction Γ X]

/-- Sheets at every point of every chart. -/
structure SheetMap (A : ClosedHermitianForm Γ X) (N : ℕ) where
  At : X → A.E → Sheets A.E → Prop
  ex : ∀ p, ∀ y ∈ ball (0 : A.E) (A.r p), ∃ D, At p y D
  smooth : ∀ {p y D}, At p y D → ∀ l, ContDiffAt ℝ ∞ (D.Q l) y
  harm : ∀ {p y D}, y ∈ ball (0 : A.E) (A.r p) → At p y D → ∀ l, ∀ᶠ z in 𝓝 y, lapl (fun z => re (A.a p z)) (D.Q l) z = 0
  pos : ∀ {p y D}, At p y D → ∀ l, 0 < D.m l
  card : ∀ {p y D}, At p y D → ∑ l, D.m l = N
  inj : ∀ {p y D}, At p y D → Function.Injective fun l => D.wt l y
  refine : ∀ {p y D}, y ∈ ball (0 : A.E) (A.r p) → At p y D → ∀ ε > 0, ∀ᶠ x in 𝓝 y, ∀ D', At p x D' → Finer D x D' ε
  move : ∀ {p q : X} {g : Γ} {y : A.E} {φ : A.E → A.E} {D : Sheets A.E}, y ∈ ball (0 : A.E) (A.r q) →
    (∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) → φ y ∈ ball (0 : A.E) (A.r p) → (∀ᶠ z in 𝓝 y, A.c q z = g • A.c p (φ z)) →
      At p (φ y) D → At q y (D.pull φ)
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ {p D}, At p 0 D → ∀ l, ‖D.wt l 0‖ ≤ C

namespace SheetMap
variable {A : ClosedHermitianForm Γ X} {N : ℕ} (S : SheetMap A N) (δ : ℝ)

theorem pick (p : X) {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) : ∃ (D : Sheets A.E) (f : Fin N → Fin D.k), S.At p y D ∧ Lab D.m f := by
  obtain ⟨D,h⟩ := S.ex p y hy
  obtain ⟨f,hf⟩ := exists_lab (S.card h)
  exact ⟨D,f,h,hf⟩

/-- The cutoff energy in a chart. -/
def enr (p : X) (y : A.E) : ℝ := open Classical in
  if h : ∃ (D : Sheets A.E) (f : Fin N → Fin D.k), S.At p y D ∧ Lab D.m f then h.choose.enr h.choose_spec.choose δ (re (A.a p y)) y else 0

/-- The cutoff current in a chart. -/
def cur (p : X) (y : A.E) : A.E →L[ℝ] ℝ := open Classical in
  if h : ∃ (D : Sheets A.E) (f : Fin N → Fin D.k), S.At p y D ∧ Lab D.m f then h.choose.cur h.choose_spec.choose δ (re (A.a p y)) y else 0

variable {S}

theorem metric_smooth (p : X) {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) : ContDiffAt ℝ ∞ (fun z => re (A.a p z)) y :=
  (A.re_smooth p).contDiffAt (isOpen_ball.mem_nhds hy)

/-- Near a point the energy and the current are given by the sheets of the point. -/
theorem near (p : X) {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) {D : Sheets A.E} (h : S.At p y D) {f : Fin N → Fin D.k} (hf : Lab D.m f) :
    ∀ᶠ x in 𝓝 y, S.enr δ p x = D.enr f δ (re (A.a p x)) x ∧ S.cur δ p x = D.cur f δ (re (A.a p x)) x := by
  have n := near_same (N := N) (D₀ := D) (y₀ := y) (b := fun z => re (A.a p z)) (metric_smooth p hy).continuousAt
    (fun v w => congrArg Complex.re (A.symm p y hy v w)) (A.semidef p hy) (S.smooth h) (S.pos h) (P := S.At p)
    (.of_forall fun x D' h' => S.smooth h') (.of_forall fun x D' h' => S.pos h') (S.refine hy h) δ
  filter_upwards [n,isOpen_ball.mem_nhds hy] with x hx mx
  have e := S.pick p mx
  have r := hx _ e.choose_spec.choose_spec.1 e.choose_spec.choose f e.choose_spec.choose_spec.2 hf
  rw [enr,cur,dite_eq_left e,dite_eq_left e]
  exact r

theorem enr_law {p q : X} {g : Γ} {y : A.E} {φ : A.E → A.E} (hy : y ∈ ball (0 : A.E) (A.r q))
    (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : A.E) (A.r p)) (e : ∀ᶠ z in 𝓝 y, A.c q z = g • A.c p (φ z)) :
    S.enr δ q y = S.enr δ p (φ y) ∧ S.cur δ q y = (S.cur δ p (φ y)).comp (fderiv ℝ φ y) := by
  obtain ⟨D,f,h,hf⟩ := S.pick p hp
  have a := (S.near δ p hp h hf).self_of_nhds
  have b := (S.near δ q hy (S.move hy hφ hp e h) (f := f) hf).self_of_nhds
  rw [a.1,a.2,b.1,b.2]
  exact pull_same hφ.self_of_nhds (S.smooth h) (A.metric_law hy hφ.self_of_nhds hp e) f

theorem enr_smooth (p : X) : ContDiffOn ℝ ∞ (S.enr δ p) (ball 0 (A.r p)) := fun y hy => by
  obtain ⟨D,f,h,hf⟩ := S.pick p hy
  exact ((HarmonicMaps.enr_smooth (S.smooth h) (metric_smooth p hy)).congr_of_eventuallyEq
    ((S.near δ p hy h hf).mono fun x hx => hx.1)).contDiffWithinAt

variable (S)
/-- The cutoff current as an invariant one-form. -/
def flux : A.OneForm where
  val := S.cur δ
  smooth p y hy := by
    obtain ⟨D,f,h,hf⟩ := S.pick p hy
    exact ((HarmonicMaps.cur_smooth (S.smooth h) (metric_smooth p hy)).congr_of_eventuallyEq
      ((S.near δ p hy h hf).mono fun x hx => hx.2)).contDiffWithinAt
  law p q g y hy φ hφ hp e := (S.enr_law δ hy hφ hp e).2

/-- The derivative of the cutoff energy as an invariant one-form. -/
def grad : A.OneForm where
  val p := fderiv ℝ (S.enr δ p)
  smooth p := (S.enr_smooth δ p).fderiv_of_isOpen isOpen_ball (by simp)
  law p q g y hy φ hφ hp e := by
    have n : S.enr δ q =ᶠ[𝓝 y] S.enr δ p ∘ φ := by
      filter_upwards [hφ.eventually_nhds,e.eventually_nhds,isOpen_ball.mem_nhds hy,
        hφ.self_of_nhds.continuousAt.eventually (isOpen_ball.mem_nhds hp)] with z h₁ h₂ h₃ h₄
      exact (S.enr_law δ h₃ h₁ h₄ h₂).1
    rw [n.fderiv_eq,fderiv_comp y (((S.enr_smooth δ p).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
      ((hφ.self_of_nhds.restrict_scalars ℝ).differentiableAt (by simp))]
end SheetMap
end HarmonicMaps
