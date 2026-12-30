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

public import LeanK6.Moduli.Stacks.NormalAction.Atlas
public import LeanK6.Moduli.Stacks.Uniformization.Compatibility

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


namespace Manifold
variable (X : Manifold)

open Uniformization.Presentation

abbrev test : Test X.atlas.Orb := ⟨X.M,X.metric,Action.toAtlas X.M⟩

def pt (x : X.atlas.Orb) : Point X.M := ⟨(X.atlas.point x).val⟩

theorem read {u v : Point X.M} (f : u ⟶ v) :
    (Action.labels X.M).map (X.test.map.map f) = f := Action.read_route X.M f

theorem presents : Presents X.test where
  full := inferInstanceAs (Action.presentationEquivalence X.M).inverse.Full
  faithful := inferInstanceAs (Action.presentationEquivalence X.M).inverse.Faithful
  reach x := ⟨X.pt x,⟨𝟙 (X.atlas.point x)⟩⟩
  basic := by
    intro p q u
    constructor
    · rintro ⟨a,k⟩
      have e := Action.label_jump X.M a
      erw [← k,X.read] at e
      change Point.label u • q.lift = p.lift
      exact (congrArg (fun g : X.M.group => g • (q.lift : X.M.space)) e).trans a.property
    · intro a
      refine ⟨⟨Point.label u,a⟩,?_⟩
      rw [← Action.reconstruct X.M (X.test.map.map u)]
      erw [X.read]
      exact (Action.route_jump X.M _ (show (⟨p.lift⟩ : X.Obj) ⟶ ⟨q.lift⟩ from
        ⟨Point.label u,a⟩)).trans (by erw [Action.straight_id,Category.id_comp])

theorem jump_eq {u v : X.Obj} (e : u = v) :
    Point.label ((Action.labels X.M).map (X.atlas.jump (eqToHom e))) = 1 := by
  subst v
  exact Action.label_jump X.M (𝟙 u)

theorem leg_eq (x : X.atlas.Orb) (z : X.E) :
    X.normal.leg x z = X.test.map.map (Point.edge (X.pt x)
      (X.pt (X.atlas.vertex (X.normal.coord x z))) 1) := by
  suffices Point.label ((Action.labels X.M).map (X.normal.leg x z)) = 1 by
    rw [← Action.reconstruct X.M (X.normal.leg x z)]
    exact congrArg (fun g => Action.route X.M (X.atlas.point x) (X.normal.coord x z) g) this
  unfold Uniformization.Normal.leg Uniformization.Normal.ref
  rw [Action.label_comp,X.jump_eq]
  exact (one_mul _).trans (Action.label_segment X.M _)

end Manifold

end LeanK6.Divisibility.NormalAction
end

