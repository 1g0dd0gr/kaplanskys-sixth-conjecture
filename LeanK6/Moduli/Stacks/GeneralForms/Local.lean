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

public import LeanK6.Moduli.Stacks.GeneralForms.Transition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {A B D : Orbifold.Atlas}

def shrink (x : V) {r : ℝ} (hr : 0 < r) : C(V,V) where
  toFun y := x + (r / max r ‖y-x‖) • (y-x)
  continuous_toFun := continuous_const.add
    ((continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      (fun _ => (hr.trans_le (le_max_left _ _)).ne')).smul (continuous_id.sub continuous_const))

theorem shrink_mem (x : V) {r : ℝ} (hr : 0 < r) (y : V) :
    shrink x hr y ∈ closedBall x r := by
  rw [Metric.mem_closedBall,dist_eq_norm]
  change ‖x + (r / max r ‖y-x‖) • (y-x) - x‖ ≤ r
  have h := hr.trans_le (le_max_left r ‖y-x‖)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr h)]
  exact (mul_le_mul_of_nonneg_left (le_max_right r ‖y-x‖) (div_pos hr h).le).trans
    (div_mul_cancel₀ r h.ne').le

theorem shrink_eq (x : V) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, shrink x hr y = y := by
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  change x + (r / max r ‖y-x‖) • (y-x) = y
  rw [max_eq_left hy,div_self hr.ne',one_smul,add_sub_cancel]

theorem continuous_germ {X : Type} [TopologicalSpace X] {s : Set V} {x : V} {ξ : V → X}
    (hs : s ∈ 𝓝 x) (hc : ContinuousOn ξ s) : ∃ φ : C(V,X), (φ : V → X) =ᶠ[𝓝 x] ξ := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨⟨ξ ∘ shrink x hr,hc.comp_continuous (shrink x hr).continuous
    (fun y => sub (shrink_mem x hr y))⟩,?_⟩
  filter_upwards [shrink_eq x hr] with y hy
  exact congrArg ξ hy

def Change.strict (ξ : C(V,A.Obj)) (η : C(W,A.Obj)) (x : V) (φ : V → W)
    (s : Set V) (hs : s ∈ 𝓝 x) (hc : ContinuousOn φ s) (hd : DifferentiableAt ℝ φ x)
    (he : ∀ᶠ y in 𝓝 x, ξ y = η (φ y)) : Change A ξ η x where
  U := s ∩ {y | ξ y = η (φ y)}
  near := inter_mem hs he
  φ := φ
  cont := hc.mono inter_subset_left
  diff := hd
  arrow _ hy := eqToHom hy.2
  continuous := by
    let U := s ∩ {y | ξ y = η (φ y)}
    refine (A.unit.comp (ξ.continuous.comp (continuous_subtypeVal (p := fun y => y ∈ U)))).congr ?_
    intro y
    have e {a b : A.Obj} (h : a = b) :
        (⟨a,a,𝟙 a⟩ : Orbifold.Arrow A.Obj) = ⟨a,b,eqToHom h⟩ := by subst b; rfl
    exact e y.property.2

def Change.germ (ξ η : C(V,A.Obj)) {x : V} (he : ξ =ᶠ[𝓝 x] η) : Change A ξ η x :=
  Change.strict ξ η x id univ univ_mem continuousOn_id differentiableAt_id he

theorem Change.germ_forms (ξ η : C(V,A.Obj)) {x : V} (he : ξ =ᶠ[𝓝 x] η)
    (E : LocalSystem A.Orb) (b : E.Z) (h : Normalized E b) (hd : (chart (A:=A) η).RegularAt E b x)
    (v : V) :
    (chart (A:=A) η).form E b x v = E.parallel (A.jump (Change.germ ξ η he).base)
      ((chart (A:=A) ξ).form E b x v) := by
  have eq : (Change.germ (A:=A) ξ η he).tangent v = v := by
    change fderiv ℝ (id : V → V) x v = _
    rw [fderiv_id]; rfl
  exact (congrArg ((chart (A:=A) η).form E b x) eq.symm).trans
    ((Change.germ (A:=A) ξ η he).natural E b h hd v)


end LeanK6.Divisibility.GeneralForms
end
