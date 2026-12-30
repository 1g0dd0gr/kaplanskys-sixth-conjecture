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

public import LeanK6.Rigidity.PeriodForms.Differential
public import LeanK6.Rigidity.HarmonicForms.BranchDerivative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open Cochain Canonical Elliptic Module
open Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.BoundaryRigidity.Tangent
variable {A B D N : Cover} (s : Model A) (t : Model B)
    {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

open ClosedHermitianForm (coords)
variable {s t}

theorem Regular.map {w : A.space → A.space → E} (h : Regular s w)
    (P : E →ₗ[ℂ] F) {w' : A.space → A.space → F} (he : ∀ x y, w' x y = P (w x y))
    (x : A.space) (v : s.K.E) :
    differential s w' x v = P (differential s w x v) := by
  let L := (coords F).toLinearMap.comp (P.comp (coords E).symm.toLinearMap)
  let R := (LinearMap.toContinuousLinearMap L).restrictScalars ℝ
  have eq (e : E) : R (coords E e) = coords F (P e) := by
    change coords F (P ((coords E).symm (coords E e))) = _
    rw [LinearEquiv.symm_apply_apply]
  apply (coords F).injective
  rw [in_coordinates,← eq,in_coordinates]
  have e : (fun z => coords F (w' (s.K.c x z) x)) =
      R ∘ (fun z => coords E (w (s.K.c x z) x)) := by
    funext z
    rw [Function.comp_apply,he,eq]
  rw [e,(R.hasFDerivAt.comp _ (h.hasDerivative x).hasFDerivAt).fderiv]
  rfl

def direction {f : A.space → B.space} (hf : s.K.Hol t.K f) (x : A.space) : s.K.E →L[ℝ] t.K.E :=
  fderiv ℝ (hf x).choose 0

theorem direction_eq {f : A.space → B.space} (hf : s.K.Hol t.K f) (x : A.space)
    [Subsingleton (t.K.chart (f x)).G] {g : s.K.E → t.K.E} (hg : ContinuousAt g 0) (h0 : g 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, f (s.K.c x z) = t.K.c (f x) (g z)) :
    direction hf x = fderiv ℝ g 0 := by
  let φ := (hf x).choose
  obtain ⟨hφ,hφ0,eφ⟩ := (hf x).choose_spec
  have small (k : s.K.E → t.K.E) (hc : ContinuousAt k 0) (hz : k 0 = 0) :
      ∀ᶠ z in 𝓝 0, k z ∈ Metric.ball 0 (t.K.r (f x)) :=
    hc.eventually (Metric.isOpen_ball.mem_nhds (by rw [hz]; exact ClosedHermitianForm.centre_mem _))
  refine Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show φ =ᶠ[𝓝 0] g from ?_)
  filter_upwards [small φ hφ.continuousAt hφ0, small g hg h0, eφ, he] with z h₁ h₂ e₁ e₂
  exact t.K.inj (f x) h₁ h₂ (e₁.symm.trans e₂)

theorem direction_orbit {f : A.space → B.space} (hf : s.K.Hol t.K f) (x : A.space)
    {g : s.K.E → t.K.E} (hg : ContDiffAt ℝ 1 g 0) (h0 : g 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, f (s.K.c x z) = t.K.c (f x) (g z)) :
    ∃ a : (t.K.chart (f x)).G, ∀ v,
      direction hf x v = (t.K.chart (f x)).turn a (fderiv ℝ g 0 v) := by
  let φ := (hf x).choose
  obtain ⟨hφ,hφ0,eφ⟩ := (hf x).choose_spec
  exact (t.K.chart (f x)).real.derivative (f:=φ) (g:=g)
    ((hφ.restrict_scalars ℝ).of_le (by norm_num)) hg
    (by rw [show φ 0 = 0 from hφ0]; exact ClosedHermitianForm.centre_mem _)
    (by rw [h0]; exact ClosedHermitianForm.centre_mem _)
    (by filter_upwards [eφ,he] with z a b using a.symm.trans b)

theorem differential_turn (w : B.space → B.space → E) (x : B.space)
    (a : (t.K.chart x).G) (v : t.K.E) :
    differential t w x ((t.K.chart x).turn a v) = differential t w x v := by
  apply (coords E).injective
  rw [in_coordinates,in_coordinates]
  exact (t.K.chart x).real.invariant a (t.K.pos x) (fun y => coords E (w y x)) v

theorem differential_direction {f : A.space → B.space} (hf : s.K.Hol t.K f) (x : A.space)
    {g : s.K.E → t.K.E} (hg : ContDiffAt ℝ 1 g 0) (h0 : g 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, f (s.K.c x z) = t.K.c (f x) (g z))
    (w : B.space → B.space → E) (v : s.K.E) :
    differential t w (f x) (direction hf x v) =
      differential t w (f x) (fderiv ℝ g 0 v) := by
  obtain ⟨a,e⟩ := direction_orbit hf x hg h0 he
  rw [e,differential_turn]

theorem Regular.pull {w : B.space → B.space → E} (h : Regular t w)
    {f : A.space → B.space} (hf : s.K.Hol t.K f)
    {w' : A.space → A.space → E} (he : ∀ x y, w' x y = w (f x) (f y))
    (x : A.space) (v : s.K.E) :
    differential s w' x v = differential t w (f x) (direction hf x v) := by
  let φ := (hf x).choose
  obtain ⟨hφ,hφ0,eφ⟩ := (hf x).choose_spec
  let G := fun z => coords E (w (t.K.c (f x) z) (f x))
  have d : DifferentiableAt ℝ G (φ 0) := by
    rw [show φ 0 = 0 from hφ0]
    exact h.hasDerivative _
  have hd := (hφ.differentiableAt (by simp)).restrictScalars ℝ
  have eg : (fun z => coords E (w' (s.K.c x z) x)) =ᶠ[𝓝 0] G ∘ φ := by
    filter_upwards [eφ] with z ez
    rw [he,ez]
    rfl
  apply (coords E).injective
  rw [in_coordinates,in_coordinates,eg.fderiv_eq,
    (d.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,show φ 0 = 0 from hφ0]
  rfl

theorem pull {f : Cover.Map A B} (hf : theory.Alg s t f)
    (ρ : B.group →* End ℂ E) (ss : Semisimple ρ) (c : H1 ρ)
    (x : A.space) (v : s.K.E) :
    differential s (s.form (ρ.comp f.hom) (restrict ρ f.hom c)) x v =
      differential t (t.form ρ c) (f.map x) (direction (s:=s) (t:=t) (f:=f.map) hf x v) :=
  (regular t ρ ss c).pull (f:=f.map) hf (theory.pull hf ρ ss c) x v

end LeanK6.Divisibility.BoundaryRigidity.Tangent
end
