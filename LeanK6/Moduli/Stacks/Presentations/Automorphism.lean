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

public import LeanK6.Moduli.Stacks.Presentations.Equation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Morphism
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000

variable {A D Z : Presentation} (f : Morphism A D Z)
    (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (kZ : ClosedHermitianForm Z)

def value (x : A.Obj) (d : D.Obj) : Z.Obj := f.obj (x,d) ⟨(x,d), f.mem (x,d)⟩

def act {d d' : D.Obj} (u : d ⟶ d') (x : A.Obj) : f.value x d ⟶ f.value x d' :=
  f.arrow (f.mem (x,d)) (f.mem (x,d')) (𝟙 x ×ₘ u)

theorem fiber_point (x : A.Obj) (d : D.Obj) :
    (f.fiber kA kD (D.atlas.vertex d)).obj (A.atlas.vertex x) = Z.atlas.vertex (f.value x d) :=
  rfl

theorem family_arrow {d d' : D.Obj} (u : d ⟶ d') (x : A.Obj) :
    ((f.family kA kD).map (D.atlas.jump u)).app (A.atlas.vertex x) =
      Z.atlas.jump (f.act u x) := by
  let : LocallyPathConnectedSpace A.atlas.Obj := locally kA.normal
  let : LocallyPathConnectedSpace D.atlas.Obj := locally kD.normal
  let F := (coordinate A.atlas D.atlas).right x
  change f.localMap.induced.map (F.induced.map (D.atlas.jump u)) = _
  rw [F.map_jump,f.localMap.map_jump]
  rfl

theorem automorphism (E : LocalSystem Z.atlas.Orb) (ss : E.Semisimple) (a : E.H)
    {d : D.Obj} (u : d ⟶ d) (x : A.Obj) (v : A.V) :
    let eta := (f.pullForm kA kD kZ E ss a (D.atlas.vertex d)).val (A.atlas.vertex x) v
    E.parallel (Z.atlas.jump (f.act u x)) eta = eta := by
  have e := Algebraic.evaluate kA kD kZ f E ss a (D.atlas.jump u) (A.atlas.vertex x) v
  rw [f.family_arrow] at e
  exact e.symm

theorem identify (E : LocalSystem Z.atlas.Orb) (ss : E.Semisimple) (a : E.H)
    {d d' : D.atlas.Orb} (γ : d ⟶ d') {H : A.atlas.Orb ⥤ Z.atlas.Orb}
    (k : kA.normal.Analytic kZ.normal H)
    (t : (E.pull (f.fiber kA kD d')).Flat (E.pull H))
    (ht : t.pushH (E.pullH (f.fiber kA kD d') a) = E.pullH H a) :
    k.restriction E ss a = kA.normal.coefficientMap t
      (kA.normal.coefficientMap (f.parallel kA kD E γ) (f.pullForm kA kD kZ E ss a d)) := by
  rw [← Algebraic.lemma_4_1]
  exact (f.regular kA kD kZ d').equivariant E ss a k t ht

end LeanK6.Divisibility.Algebraic.Morphism
end
