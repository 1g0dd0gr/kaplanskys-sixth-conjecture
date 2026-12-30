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

public import LeanK6.Moduli.Stacks.GeneralForms.Tangent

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


variable {I J : Type*} (P : I → Test A.Orb) (Q : J → Test B.Orb)

theorem ChartLift.spans {ξ : C(V,A.Obj)} {x : V} {i : I} (U : ChartLift A (P i) ξ x) :
    SpansAt P ξ x := by
  apply tangents_of_local
  filter_upwards [U.lift] with y hy
  obtain ⟨g,e⟩ := hy
  have h : Generated P ((chart (A:=A) ξ).edge x y ≫ A.jump g) := by
    rw [e]
    exact Generated.comp (.jump U.base) (.image i _)
  have w := h.comp (Generated.jump (Groupoid.inv g))
  erw [Category.assoc,← A.jump_comp,Groupoid.comp_inv,A.jump_id,Category.comp_id] at w
  exact w

variable (E : LocalSystem B.Orb) (b : E.Z) (h : Tested Q E b)
    (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)} (ht : SpansAt P ξ x)
    {F G : A.Map B} (f : Change B (F.onPoints.comp ξ) η x)
    (g : Change B (G.onPoints.comp ξ) ζ x)
    (hf : (chart (A:=B) η).RegularAt E b (f.φ x))
    (hg : (chart (A:=B) ζ).RegularAt E b (g.φ x))
    (af : StackHol P Q F) (ag : StackHol P Q G)

include h ht

include hf hg af ag in
theorem stack_equivariance (T : (E.pull F.induced).Flat (E.pull G.induced))
    (e : T.pushH (E.pullH F.induced (E.classOf b)) = E.pullH G.induced (E.classOf b)) (v : V) :
    restriction E b ξ G g v = T.app (A.vertex (ξ x)) (restriction E b ξ F f v) := by
  obtain ⟨u,hu⟩ := pull_chart F ξ E b f h.1 hf
  obtain ⟨w,hw⟩ := pull_chart G ξ E b g h.1 hg
  exact (hw v).symm.trans ((tangent_equivariance (stack_pull P Q E b h F af) (stack_pull P Q E b h G ag)
    T e ξ ht u w v).trans (congrArg (T.app _) (hu v)))

include hf af in
theorem stack_vanishes (e : E.pullH F.induced (E.classOf b) = 0) (v : V) :
    restriction E b ξ F f v = 0 := by
  let Z : (E.pull F.induced).Flat (E.pull F.induced) := ⟨fun _ => 0,fun _ _ => (map_zero _).symm⟩
  exact stack_equivariance P Q E b h ξ ht f f hf hf af af Z (by rw [e,map_zero]) v

variable (M : Atlas.Family A D B) {d d' : D.Obj} (γ : D.vertex d ⟶ D.vertex d')
    (u : Change B ((M.left d).onPoints.comp ξ) η x)
    (w : Change B ((M.left d').onPoints.comp ξ) ζ x)
    (a : StackHol P Q (M.left d)) (c : StackHol P Q (M.left d'))

include a c

theorem stack_lemma_4_1
    (hu : (chart (A:=B) η).RegularAt E b (u.φ x))
    (hw : (chart (A:=B) ζ).RegularAt E b (w.φ x)) (v : V) :
    restriction E b ξ (M.left d') w v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map γ) (restriction E b ξ (M.left d) u v) :=
  stack_equivariance P Q E b h ξ ht u w hu hw a c
    (E.forward (M.tracks γ)) (E.prism_class (M.tracks γ) (E.classOf b)) v

theorem lifted_lemma_4_1 {i j : J} (l : ChartLift B (Q i) η (u.φ x))
    (k : ChartLift B (Q j) ζ (w.φ x)) (v : V) :
    restriction E b ξ (M.left d') w v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map γ) (restriction E b ξ (M.left d) u v) :=
  stack_lemma_4_1 P Q E b h ξ ht M γ u w a c (l.form E b h.1 (h.2 i)).1
    (k.form E b h.1 (h.2 j)).1 v


end LeanK6.Divisibility.GeneralForms
end
