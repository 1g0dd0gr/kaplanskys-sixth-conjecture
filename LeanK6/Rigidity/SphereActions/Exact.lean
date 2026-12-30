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

public import LeanK6.Rigidity.SphereActions.Patch
public import LeanK6.Rigidity.SphereActions.Stacks
public import LeanK6.Rigidity.HarmonicForms.Potential
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

set_option autoImplicit false

/-! §4.1. Closed one-forms with values in a representation on the spaces of
labelled stable spheres have primitives: they have primitives in the
charts, and all maps lift through the coverings of these spaces. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

/-- Functions with prescribed smooth derivatives in the charts are smooth. -/
theorem primitive_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ → V →L[ℝ] V}
    (F : K.Field σ) {β : X → V} (h : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p),
      HasFDerivAt (fun x => β (K.c p x)) (F.val p x) x) : Primitive F β := by
  refine ⟨fun p => (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mpr
    ⟨fun x hx => (h p x hx).differentiableAt.differentiableWithinAt,
      (F.smooth p).congr fun x hx => (h p x hx).fderiv⟩,fun p x hx => (h p x hx).fderiv⟩

/-- Closed one-forms have primitives if all maps lift through coverings. -/
theorem exact_of_paving {S N : Type*} [TopologicalSpace S] [Group N] [MulAction N S]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] [Nonempty X] {P : S → X}
    (h : letI := K.top; Spheres.Paving P N) : Exact K := by
  intro V _ _ _ σ F cl
  let _ := K.top
  have h₀ (p : X) : ∃ u : K.E → V, ∀ x ∈ ball (0 : K.E) (K.r p), HasFDerivAt u (F.val p x) x :=
    (convex_ball (0 : K.E) (K.r p)).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
      (fun x hx => (F.diff p hx).differentiableWithinAt) (cl p)
  choose u hu using h₀
  have const_change (p q : X) (φ : K.E → K.E) (N : Set K.E)
      (oN : IsOpen N) (sub : N ⊆ ball (0 : K.E) (K.r q))
      (sφ : ContDiffOn ℂ ∞ φ N) (mφ : MapsTo φ N (ball (0 : K.E) (K.r p)))
      (eq : ∀ z ∈ N, K.c q z = (1 : Γ) • K.c p (φ z))
      (b : K.E) (δ : ℝ) (δ0 : 0 < δ) (hδ : ball b δ ⊆ N) :
      ∀ z ∈ ball b δ, u p (φ z)-u q z = u p (φ b)-u q b := by
    have d : ∀ z ∈ N, HasFDerivAt (fun z => u p (φ z)-u q z) (0 : K.E →L[ℝ] V) z := fun z hz => by
      have c : ContDiffAt ℂ ∞ φ z := sφ.contDiffAt (oN.mem_nhds hz)
      have d₁ : HasFDerivAt φ (fderiv ℝ φ z) z :=
        ((c.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
      have d₂ := ((hu p (φ z) (mφ hz)).comp z d₁).sub (hu q z (sub hz))
      have : (F.val p (φ z)).comp (fderiv ℝ φ z)-F.val q z = 0 := by
        refine ContinuousLinearMap.ext fun w => ?_
        have l := F.law p q 1 z (sub hz) φ (by
          filter_upwards [oN.mem_nhds hz] with y hy using sφ.contDiffAt (oN.mem_nhds hy)) (mφ hz) (by
            filter_upwards [oN.mem_nhds hz] with y hy using eq y hy) w
        rw [map_one] at l
        change F.val p (φ z) (fderiv ℝ φ z w)-F.val q z w = 0
        rw [l]; exact sub_self _
      rwa [this] at d₂
    intro z hz
    have := (convex_ball b δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun z => u p (φ z)-u q z) (C := 0) (fun y hy => (d y (hδ hy)).differentiableAt)
      (fun y hy => by rw [(d y (hδ hy)).fderiv,norm_zero]) (mem_ball_self δ0) hz
    rw [zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  let back (p : X) : X → K.E := Function.invFunOn (K.c p) (ball 0 (K.r p))
  have hb (p : X) (x : K.E) (hx : x ∈ ball (0 : K.E) (K.r p)) :
      u p (back p (K.c p x)) = u p x := by
    obtain ⟨g,e⟩ := (K.chart p).orbit x hx (back p (K.c p x))
      (Function.invFunOn_apply_mem hx) (Function.invFunOn_apply_eq hx).symm
    have t := const_change p p ((K.chart p).turn g) _ isOpen_ball subset_rfl
      ((K.chart p).turn g).contDiff.contDiffOn (fun _ hz => ((K.chart p).mem g).mpr hz)
      (fun z hz => by rw [one_smul,(K.chart p).fixed _ z hz]) 0 (K.r p)
      (K.pos p) subset_rfl x hx
    rw [map_zero,sub_self] at t
    exact (congrArg (u p) e).trans (sub_eq_zero.mp t)
  obtain ⟨β,hβ⟩ := h.exists_patch (fun p => K.c p '' ball 0 (K.r p))
    (fun p => K.image p _ subset_rfl isOpen_ball) id (fun p => ⟨0,centre_mem p,K.centre p⟩)
    (fun p x => u p (back p x)) (fun p q x hp hq => by
      obtain ⟨a,ha,rfl⟩ := hp
      obtain ⟨b,hb',e⟩ := hq
      obtain ⟨φ,N,oN,bN,sub,φb,sφ,mφ,eq,-⟩ := K.change p q 1 a ha b hb' (by rw [one_smul,e])
      obtain ⟨δ,δ0,hδ⟩ := Metric.isOpen_iff.mp oN b bN
      have val : ∀ z ∈ N, u p (back p (K.c q z))-u q (back q (K.c q z)) = u p (φ z)-u q z :=
        fun z hz => by
          rw [hb q z (sub hz),eq z hz,one_smul,hb p _ (mφ hz)]
      have const := const_change p q φ N oN sub sφ mφ eq b δ δ0 hδ
      have o := K.image q _ (hδ.trans sub) isOpen_ball
      filter_upwards [o.mem_nhds ⟨b,mem_ball_self δ0,e⟩] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [val z (hδ hz),const z hz,← val b bN,e])
  refine ⟨β,primitive_of F fun p x hx => ?_⟩
  have near := hβ p (K.c p x) ⟨x,hx,rfl⟩
  have c : ContinuousAt (K.c p) x := (K.cont p).continuousAt (isOpen_ball.mem_nhds hx)
  refine ((hu p x hx).add_const (β (K.c p x)-u p (back p (K.c p x)))).congr_of_eventuallyEq ?_
  filter_upwards [c.eventually near,isOpen_ball.mem_nhds hx] with y h₁ h₂
  rw [← h₁,hb p y h₂,add_sub_cancel]
end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm

namespace LeanK6.PeriodMaps.Spheres
open Harmonic

/-- Closed one-forms on the spaces of labelled stable spheres have primitives. -/
theorem kahler_exact {m r : ℕ} [NeZero r] (hm : 2 ≤ m) :
    Elliptic.ClosedHermitianForm.Exact (kahler (r := r) hm) :=
  Elliptic.ClosedHermitianForm.exact_of_paving (P := Labelled.param r) (paving m r)

end LeanK6.PeriodMaps.Spheres
end
