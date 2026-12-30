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

public import LeanK6.Moduli.Stacks.GeneralForms.Model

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

variable {A B D : Orbifold.Atlas}
variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

structure ChartLift (B : Orbifold.Atlas) (Q : Test B.Orb) (η : C(W,B.Obj)) (x : W) where
  origin : Point Q.model
  φ : W → Q.metric.K.E
  centre : φ x = 0
  regular : DifferentiableAt ℝ φ x
  base : η x ⟶ B.point (Q.map.obj origin)
  lift : ∀ᶠ y in 𝓝 x,
    ∃ g : η y ⟶ B.point (Q.map.obj ⟨Q.metric.K.c origin.lift (φ y)⟩),
      (chart (A:=B) η).edge x y ≫ B.jump g = B.jump base ≫
        Q.map.map (Point.edge origin ⟨Q.metric.K.c origin.lift (φ y)⟩ 1)

namespace ChartLift

variable {Q : Test B.Orb} {η : C(W,B.Obj)} {x : W} (f : ChartLift B Q η x)
    (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b) (h : Q.Harmonic E b)

include n in
theorem primitive :
    ∀ᶠ y in 𝓝 x, (chart (A:=B) η).potential E b x y =
      E.T (B.jump f.base) (Probe.coordinatesAt Q.metric _ (E.pullZ Q.map b) f.origin (f.φ y)) := by
  filter_upwards [f.lift] with y hy
  obtain ⟨g,e⟩ := hy
  have a := congrArg (b.val _ _) e
  erw [b.property,b.property,n,n,map_zero (E.T _),add_zero,zero_add] at a
  exact a

include n h in
theorem form :
    (chart (A:=B) η).RegularAt E b x ∧ ∀ v,
      (chart (A:=B) η).form E b x v =
        E.T (B.jump f.base) (Q.value E b f.origin (fderiv ℝ f.φ x v)) := by
  have k := Probe.regular _ _ _ h f.origin
  obtain ⟨d,e⟩ := k.pre f.centre f.regular
  obtain ⟨d',e'⟩ := d.map (E.T (B.jump f.base)) (g := (chart (A:=B) η).potential E b x)
    (f.primitive E b n)
  exact ⟨d',fun v => (e' v).trans (congrArg (E.T _) (e v))⟩

end ChartLift

variable {I J : Type*} (P : I → Test A.Orb) (Q : J → Test B.Orb)
    (spans : Spans P) (E : LocalSystem B.Orb) (b : E.Z) (h : Tested Q E b)

include h spans in
theorem analytic_lemma_4_1 (M : Atlas.Family A D B) {d d' : D.Obj} (γ : D.vertex d ⟶ D.vertex d')
    (af : HolomorphicOn P Q (M.left d)) (ag : HolomorphicOn P Q (M.left d'))
    (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}
    (f : Change B ((M.left d).onPoints.comp ξ) η x) (g : Change B ((M.left d').onPoints.comp ξ) ζ x)
    {i j : J} (u : ChartLift B (Q i) η (f.φ x)) (w : ChartLift B (Q j) ζ (g.φ x))
    (v : V) :
    restriction E b ξ (M.left d') g v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map γ) (restriction E b ξ (M.left d) f v) :=
  hodge_lemma_4_1 P Q E b h spans M γ af ag ξ f g (u.form E b h.1 (h.2 i)).1
    (w.form E b h.1 (h.2 j)).1 v


end LeanK6.Divisibility.GeneralForms
end
