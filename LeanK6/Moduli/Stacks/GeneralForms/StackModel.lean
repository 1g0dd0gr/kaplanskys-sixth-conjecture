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

public import LeanK6.Moduli.Stacks.GeneralForms.Along
public import LeanK6.Moduli.Stacks.GeneralForms.Slices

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


namespace Test

variable (P : Test A.Orb) {Q R : Test B.Orb} {F G : A.Orb ⥤ B.Orb}
    (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)
    (α : F ⟶ G) (u : P.StackLift Q F) (w : P.StackLift R G)
    (hf : Q.Harmonic E b) (hg : R.Harmonic E b)

include n u w hf hg

theorem along_stack (p : Point P.model) (v : P.metric.K.E) :
    P.atModel (E.pull G) (E.pullH G (E.classOf b)) p v =
      E.parallel (α.app (P.map.obj p))
        (P.atModel (E.pull F) (E.pullH F (E.classOf b)) p v) := by
  have d := P.stack_harmonic Q F u E b n hf
  have d' := P.stack_harmonic R G w E b n hg
  exact (Probe.form _ _ _ d' p v).symm.trans ((P.transport_value α E b d d' p v).trans
    (congrArg (E.parallel _) (Probe.form _ _ _ d p v)))

theorem along_stack_period {x y : Point P.model} (p : x ⟶ y) :
    b.val _ _ (G.map (P.map.map p)) =
      E.parallel (α.app (P.map.obj x)) (b.val _ _ (F.map (P.map.map p))) :=
  P.transport E b α (P.stack_harmonic Q F u E b n hf) (P.stack_harmonic R G w E b n hg) p

theorem along_stack_chart (nf : Normalized (E.pull F) (E.pullZ F b))
    (ng : Normalized (E.pull G) (E.pullZ G b)) {ξ : C(V,A.Obj)} {x : V}
    (h : ChartLift A P ξ x) (v : V) :
    ((chart (A:=A) ξ).map G).form E b x v =
      E.parallel (α.app (A.vertex (ξ x))) (((chart (A:=A) ξ).map F).form E b x v) := by
  have d := P.stack_harmonic Q F u E b n hf
  have d' := P.stack_harmonic R G w E b n hg
  refine ((h.form _ _ ng d').2 v).trans ?_
  rw [P.transport_value α E b d d']
  exact ((E.forward α).natural (A.jump h.base) _).symm.trans
    (congrArg ((E.forward α).app _) ((h.form _ _ nf d).2 v).symm)

end Test

open scoped CategoryTheory.Prod

variable {R : Type} [Groupoid.{0} R] (M : A.Orb × R ⥤ B.Orb)
    (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)
    {d d' : R} (γ : d ⟶ d') (P : Test A.Orb) {Q Q' : Test B.Orb}
    (u : P.StackLift Q (atPoint M d)) (w : P.StackLift Q' (atPoint M d'))
    (hf : Q.Harmonic E b) (hg : Q'.Harmonic E b)

include n u w hf hg in
theorem model_lemma_4_1 (p : Point P.model) (v : P.metric.K.E) :
    P.atModel (E.pull (atPoint M d')) (E.pullH (atPoint M d') (E.classOf b)) p v =
      E.parallel (M.map (𝟙 (P.map.obj p) ×ₘ γ))
        (P.atModel (E.pull (atPoint M d)) (E.pullH (atPoint M d) (E.classOf b)) p v) :=
  P.along_stack E b n (alongPath M γ) u w hf hg p v


end LeanK6.Divisibility.GeneralForms
end
