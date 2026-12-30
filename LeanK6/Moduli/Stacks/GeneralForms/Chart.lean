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

public import LeanK6.Moduli.Stacks.GeneralForms.Transport
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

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

variable {A B : Orbifold.Atlas}

def chart (ξ : C(V,A.Obj)) : Plot A.Orb V where
  pt x := A.vertex (ξ x)
  edge x y := A.segment ((Path.Homotopic.Quotient.mk (Path.segment x y)).map ξ)
  refl x := by
    rw [Path.segment_same]
    exact A.segment_refl _
  comp x y z := by
    rw [← A.segment_trans]
    apply congrArg A.segment
    let p := Path.Homotopic.Quotient.mk (Path.segment x y)
    let q := Path.Homotopic.Quotient.mk (Path.segment y z)
    refine Eq.trans ?_ (congrArg (fun t : Path.Homotopic.Quotient x z => t.map ξ)
      (Subsingleton.elim (p.trans q) _))
    exact ((FundamentalGroupoid.map ξ).map_comp (FundamentalGroupoid.fromPath p)
      (FundamentalGroupoid.fromPath q)).symm

theorem chart_edge (ξ : C(V,A.Obj)) {x y : V} (p : Path x y) :
    (chart (A:=A) ξ).edge x y = A.segment ⟦p.map ξ.continuous⟧ := by
  exact congrArg (fun t : Path.Homotopic.Quotient x y => A.segment (t.map ξ))
    (Subsingleton.elim (Path.Homotopic.Quotient.mk (Path.segment x y))
      (Path.Homotopic.Quotient.mk p))

theorem chart_image (F : A.Map B) (ξ : C(V,A.Obj)) (x y : V) :
    ((chart (A:=A) ξ).map F.induced).edge x y =
      (chart (A:=B) (F.onPoints.comp ξ)).edge x y := by
  change F.induced.map (A.segment ⟦(Path.segment x y).map ξ.continuous⟧) = _
  rw [F.map_segment]
  rfl

theorem curve_primitive (ξ : C(V,A.Obj)) {Y : Type} [Groupoid.{0} Y]
    (F : A.Orb ⥤ Y) (E : LocalSystem Y) (b : E.Z) (γ : C(ℝ,V)) (t : ℝ) :
    Atlas.primitive (A:=A) E b F (ξ.comp γ) t =
      ((chart (A:=A) ξ).map F).potential E b (γ 0) (γ t) := by
  let p : Path (γ 0) (γ t) :=
    ⟨⟨fun u => γ (u.val * t),γ.continuous.comp (continuous_subtypeVal.mul continuous_const)⟩,
      by simp,by simp⟩
  exact congrArg (fun r => b.val _ _ (F.map r)) (chart_edge ξ p).symm

theorem curve_derivative (ξ : C(V,A.Obj)) {Y : Type} [Groupoid.{0} Y]
    (F : A.Orb ⥤ Y) (E : LocalSystem Y) (b : E.Z) (γ : C(ℝ,V)) {v : V}
    (hd : HasDerivAt γ v 0) (h : ((chart (A:=A) ξ).map F).RegularAt E b (γ 0)) :
    HasValue (Atlas.primitive (A:=A) E b F (ξ.comp γ))
      (((chart (A:=A) ξ).map F).form E b (γ 0) v) := by
  rw [funext (curve_primitive ξ F E b γ)]
  exact ((chart (A:=A) ξ).map F).curve E b _ h rfl hd

def Normalized (E : LocalSystem A.Orb) (b : E.Z) : Prop :=
  ∀ {x y : A.Obj} (g : x ⟶ y), b.val _ _ (A.jump g) = 0

theorem Normalized.pull (F : A.Map B) (E : LocalSystem B.Orb) (b : E.Z)
    (h : Normalized E b) : Normalized (E.pull F.induced) (E.pullZ F.induced b) := by
  intro x y g
  change b.val _ _ (F.induced.map (A.jump g)) = 0
  rw [F.map_jump]
  exact h _


end LeanK6.Divisibility.GeneralForms
end
