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

public import LeanK6.Moduli.Stacks.GeneralForms.LocalTesting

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

def Tested (E : LocalSystem B.Orb) (b : E.Z) : Prop :=
  Normalized E b ∧ ∀ j, (Q j).Harmonic E b

def HolomorphicOn (F : A.Map B) : Prop :=
  ∀ i, ∃ j, Nonempty ((P i).Lift (Q j) F.induced)

variable (E : LocalSystem B.Orb) (b : E.Z) (h : Tested Q E b)

include h in
theorem tested_pull (F : A.Map B) (hf : HolomorphicOn P Q F) :
    Tested P (E.pull F.induced) (E.pullZ F.induced b) := by
  refine ⟨Normalized.pull F E b h.1,fun i => ?_⟩
  obtain ⟨j,⟨φ⟩⟩ := hf i
  exact (P i).lift_harmonic (Q j) _ _ φ (h.2 j)

variable (spans : Spans P) {F G : A.Map B}
    (af : HolomorphicOn P Q F) (ag : HolomorphicOn P Q G)

include spans h af ag

theorem hodge_transport (α : F.induced ⟶ G.induced) :
    E.pullZ G.induced b = (E.forward α).pushZ (E.pullZ F.induced b) :=
  test_homotopy P spans α E b (Normalized.pull F E b h.1) (Normalized.pull G E b h.1)
    (tested_pull P Q E b h F af).2 (tested_pull P Q E b h G ag).2

theorem hodge_equivariance (T : (E.pull F.induced).Flat (E.pull G.induced))
    (cohomology : T.pushH (E.pullH F.induced (E.classOf b)) = E.pullH G.induced (E.classOf b)) :
    E.pullZ G.induced b = T.pushZ (E.pullZ F.induced b) :=
  test_equivariance P spans _ _ (Normalized.pull F E b h.1) (Normalized.pull G E b h.1)
    (tested_pull P Q E b h F af).2 (tested_pull P Q E b h G ag).2 T cohomology

omit ag in
theorem hodge_vanishes (hz : E.pullH F.induced (E.classOf b) = 0) :
    E.pullZ F.induced b = 0 := by
  let T : (E.pull F.induced).Flat (E.pull F.induced) :=
    ⟨fun _ => 0,fun _ _ => (map_zero _).symm⟩
  have eq : T.pushH (E.pullH F.induced (E.classOf b)) = E.pullH F.induced (E.classOf b) := by
    rw [hz,map_zero]
  refine (hodge_equivariance P Q E b h spans af af T eq).trans ?_
  exact Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)

theorem hodge_forms (α : F.induced ⟶ G.induced)
    (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}
    (f : Change B (F.onPoints.comp ξ) η x) (g : Change B (G.onPoints.comp ξ) ζ x)
    (hf : (chart (A:=B) η).RegularAt E b (f.φ x)) (hg : (chart (A:=B) ζ).RegularAt E b (g.φ x))
    (v : V) :
    restriction E b ξ G g v = E.parallel (α.app (A.vertex (ξ x))) (restriction E b ξ F f v) :=
  restriction_flat E b ξ f g h.1 hf hg (E.forward α)
    (hodge_transport P Q E b h spans af ag α) v

omit af ag in
theorem hodge_lemma_4_1 (M : Atlas.Family A D B) {d d' : D.Obj} (γ : D.vertex d ⟶ D.vertex d')
    (af : HolomorphicOn P Q (M.left d)) (ag : HolomorphicOn P Q (M.left d'))
    (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}
    (f : Change B ((M.left d).onPoints.comp ξ) η x) (g : Change B ((M.left d').onPoints.comp ξ) ζ x)
    (hf : (chart (A:=B) η).RegularAt E b (f.φ x)) (hg : (chart (A:=B) ζ).RegularAt E b (g.φ x))
    (v : V) :
    restriction E b ξ (M.left d') g v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map γ) (restriction E b ξ (M.left d) f v) :=
  hodge_forms P Q E b h spans af ag (M.tracks γ) ξ f g hf hg v


end LeanK6.Divisibility.GeneralForms
end
