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

public import LeanK6.Rigidity.HarmonicForms.Line
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

set_option autoImplicit false

/-! §4.1. A space with finitely many maps to the Riemann sphere, which are
holomorphic in local coordinates and separate the tangent vectors. At every
point there is a chart in which the affine coordinates centred at the
values of these maps are a linear isometry up to first order, and in which
the coordinates of the chart are recovered by the orthogonal projection to
the tangent space. In this chart the induced metric is constant up to
second order. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic
open Topology Filter Module Set Metric
open scoped ContDiff
open Line

/-- Finitely many holomorphic maps to the Riemann sphere which are the
components of an immersion. -/
structure Immersed (X : Type) [TopologicalSpace X] where
  I : Type
  [fin : Fintype I]
  y : I → X → OnePoint ℂ
  n : ℕ
  chart : ∀ p, ∃ e : OpenPartialHomeomorph X (Fin n → ℂ), p ∈ e.source ∧
    (∀ z ∈ e.target, ∀ i, Holo (fun z => y i (e.symm z)) z) ∧
      ∀ v, (∀ i, speed (lft (y i p)) (fun z => y i (e.symm z)) (e p) v = 0) → v = 0

attribute [instance] Immersed.fin

namespace Immersed
variable {X : Type} [TopologicalSpace X] (S : Immersed X)

/-- The model of the tangent spaces. -/
abbrev E : Type := EuclideanSpace ℂ (Fin S.n)

/-- The space of the affine coordinates. -/
abbrev M : Type := EuclideanSpace ℂ S.I

/-- The affine coordinates centred at a point. -/
def near (p x : X) : S.M := WithLp.toLp 2 fun i => chi (lft (S.y i p)) (S.y i x)

theorem near_apply (p x : X) (i : S.I) : S.near p x i = chi (lft (S.y i p)) (S.y i x) := rfl

theorem near_self (p : X) : S.near p p = 0 := by
  ext i; rw [near_apply,chi_self]; rfl

section Coordinates
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : W → X} {z : W} {p : X}

theorem near_smooth (h : ∀ i, Holo (fun z => S.y i (f z)) z)
    (o : ∀ i, her (lft (S.y i p)) (lft (S.y i (f z))) ≠ 0) :
    ContDiffAt ℂ ω (fun z => S.near p (f z)) z :=
  contDiffAt_euclidean.mpr fun i => by
    obtain ⟨s,hs⟩ := h i
    exact hs.chi_smooth (o i)

theorem near_deriv (h : ∀ i, Holo (fun z => S.y i (f z)) z)
    (o : ∀ i, her (lft (S.y i p)) (lft (S.y i (f z))) ≠ 0) (v : W) (i : S.I) :
    (fderiv ℂ (fun z => S.near p (f z)) z v) i =
      fderiv ℂ (fun z => chi (lft (S.y i p)) (S.y i (f z))) z v := by
  have d := ((S.near_smooth h o).differentiableAt (by simp)).hasFDerivAt
  have e := (EuclideanSpace.proj i : S.M →L[ℂ] ℂ).hasFDerivAt.comp z d
  exact (congrArg (fun l : W →L[ℂ] ℂ => l v) e.fderiv).symm

theorem off_near (h : ∀ i, Holo (fun z => S.y i (f z)) z)
    (o : ∀ i, her (lft (S.y i p)) (lft (S.y i (f z))) ≠ 0) :
    ∀ᶠ z' in 𝓝 z, ∀ i, her (lft (S.y i p)) (lft (S.y i (f z'))) ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨s,hs⟩ := h i
  filter_upwards [hs.near,hs.smooth.continuousAt.eventually
    ((her (lft (S.y i p))).continuous.continuousAt.eventually_ne (hs.off_iff.mp (o i)))] with z' h₁ h₂
  exact h₁.off_iff.mpr h₂
end Coordinates

/-- A normal chart at a point. -/
structure Normal (p : X) where
  ε : OpenPartialHomeomorph X S.E
  r : ℝ
  ι : S.E →ₗᵢ[ℂ] S.M
  pos : 0 < r
  sub : ball 0 r ⊆ ε.target
  src : p ∈ ε.source
  zero : ε p = 0
  holo : ∀ z ∈ ball 0 r, ∀ i, Holo (fun z => S.y i (ε.symm z)) z
  off : ∀ z ∈ ball 0 r, ∀ i, her (lft (S.y i p)) (lft (S.y i (ε.symm z))) ≠ 0
  eq : ∀ z ∈ ball 0 r, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (S.near p (ε.symm z)) = z
  deriv : fderiv ℂ (fun z => S.near p (ε.symm z)) 0 = ι.toContinuousLinearMap

theorem adjoint_isometry {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (ι : E →ₗᵢ[ℂ] M) (w : E) : ContinuousLinearMap.adjoint ι.toContinuousLinearMap (ι w) = w :=
  ext_inner_right ℂ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact ι.inner_map_map w v

/-- An isometry onto the range of an injective map. -/
theorem exists_isometry {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [FiniteDimensional ℂ M] (A : (Fin n → ℂ) →L[ℂ] M) (hA : Function.Injective A) :
    ∃ ι : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] M, ∀ v, ∃ w, ι w = A v := by
  let V := LinearMap.range A.toLinearMap
  have hV : finrank ℂ V = n := by
    rw [LinearMap.finrank_range_of_inj hA,finrank_fin_fun]
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hV)
  refine ⟨V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry,fun v => ⟨b.repr ⟨A v,v,rfl⟩,?_⟩⟩
  change ((b.repr.symm (b.repr ⟨A v,v,rfl⟩) : V) : M) = A v
  rw [b.repr.symm_apply_apply]

/-- Every point has a normal chart. -/
theorem exists_normal (p : X) : Nonempty (S.Normal p) := by
  obtain ⟨e,pe,he,im⟩ := S.chart p
  have te := e.map_source pe
  have ze : e.symm (e p) = p := e.left_inv pe
  have h₀ := he _ te
  have o₀ : ∀ i, her (lft (S.y i p)) (lft (S.y i (e.symm (e p)))) ≠ 0 := fun i => by
    rw [ze]; exact her_lft _
  let J : (Fin S.n → ℂ) → S.M := fun z => S.near p (e.symm z)
  have sJ : ContDiffAt ℂ ω J (e p) := S.near_smooth h₀ o₀
  have J0 : J (e p) = 0 := by change S.near p (e.symm (e p)) = 0; rw [ze,near_self]
  let A := fderiv ℂ J (e p)
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun v hv => im v fun i => ?_
    rw [speed_apply,← S.near_deriv h₀ o₀ v i]
    change _*(A v) i = 0
    rw [hv]; exact mul_zero _
  obtain ⟨ι,hι⟩ := exists_isometry A hA
  let π := ContinuousLinearMap.adjoint ι.toContinuousLinearMap
  have πA : ∀ v, ι (π (A v)) = A v := fun v => by
    obtain ⟨w,hw⟩ := hι v
    rw [← hw]; exact congrArg ι (adjoint_isometry ι w)
  let B₀ : (Fin S.n → ℂ) →ₗ[ℂ] S.E := (π.comp A).toLinearMap
  have hB : Function.Injective B₀ := fun v w h => hA (by
    rw [← πA v,← πA w]; exact congrArg ι h)
  let B : (Fin S.n → ℂ) ≃L[ℂ] S.E :=
    (B₀.linearEquivOfInjective hB (by simp)).toContinuousLinearEquiv
  have hBA : (B : (Fin S.n → ℂ) →L[ℂ] S.E) = π.comp A := ContinuousLinearMap.ext fun v => rfl
  let h : (Fin S.n → ℂ) → S.E := fun z => π (J z)
  have sh : ContDiffAt ℂ ω h (e p) := π.contDiff.contDiffAt.comp _ sJ
  have dh : HasFDerivAt h (B : (Fin S.n → ℂ) →L[ℂ] S.E) (e p) := by
    rw [hBA]; exact π.hasFDerivAt.comp _ (sJ.differentiableAt (by simp)).hasFDerivAt
  let ε₀ := sh.toOpenPartialHomeomorph h dh (by simp)
  have s₀ : e p ∈ ε₀.source := sh.mem_toOpenPartialHomeomorph_source dh (by simp)
  have h0 : ε₀ (e p) = 0 := by change π (J (e p)) = 0; rw [J0,map_zero]
  have t₀ : (0 : S.E) ∈ ε₀.target := by rw [← h0]; exact ε₀.map_source s₀
  have g0 : ε₀.symm 0 = e p := by rw [← h0,ε₀.left_inv s₀]
  have sg : ContDiffAt ℂ ω ε₀.symm 0 := ε₀.contDiffAt_symm t₀ (by rw [g0]; exact dh) (by
    rw [g0]; exact sh)
  have dg : HasFDerivAt ε₀.symm (B.symm : S.E →L[ℂ] (Fin S.n → ℂ)) 0 :=
    ε₀.hasFDerivAt_symm t₀ (by rw [g0]; exact dh)
  let ε := e.trans ε₀
  have src : p ∈ ε.source := by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨pe,s₀⟩
  have zero : ε p = 0 := h0
  have tar : (0 : S.E) ∈ ε.target := by rw [← zero]; exact ε.map_source src
  have n₁ : ∀ᶠ z in 𝓝 (0 : S.E), ∀ i, her (lft (S.y i p)) (lft (S.y i (e.symm (ε₀.symm z)))) ≠ 0 := by
    have c := sg.continuousAt
    rw [ContinuousAt,g0] at c
    exact c.eventually (S.off_near h₀ o₀)
  obtain ⟨r,r0,hr⟩ := Metric.eventually_nhds_iff_ball.mp
    ((ε.open_target.eventually_mem tar).and ((sg.eventually (by simp)).and n₁))
  have tt {z : S.E} (hz : z ∈ ball (0 : S.E) r) : z ∈ ε₀.target ∧ ε₀.symm z ∈ e.target := by
    have := (hr z hz).1
    rw [OpenPartialHomeomorph.trans_target] at this
    exact this
  refine ⟨⟨ε,r,ι,r0,fun z hz => (hr z hz).1,src,zero,fun z hz i => ?_,fun z hz => (hr z hz).2.2,
    fun z hz => ε₀.right_inv (tt hz).1,?_⟩⟩
  · exact (he _ (tt hz).2 i).comp (hr z hz).2.1
  · have dJ : HasFDerivAt J A (ε₀.symm 0) := by
      rw [g0]; exact (sJ.differentiableAt (by simp)).hasFDerivAt
    refine (dJ.comp 0 dg).fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
    change A (B.symm w) = ι w
    rw [← πA]
    exact congrArg ι (B.apply_symm_apply w)
end Immersed

end LeanK6.PeriodMaps.Harmonic
end
