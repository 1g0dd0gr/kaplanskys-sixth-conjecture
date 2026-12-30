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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchRepresentative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.LocalSystem
open CategoryTheory

universe u v r s

variable {A : Type u} {Z : Type r} [Groupoid.{v} A] [Groupoid.{s} Z]
    (E : LocalSystem Z) {F G : A ⥤ Z} {σ : Z ⥤ Z}
    (α : F ⟶ G ⋙ σ) (P : (E.pull σ).Flat E)

def identify : (E.pull F).Flat (E.pull G) where
  app x := (P.app (G.obj x)).comp ((E.forward α).app x)
  natural {x y} p t := by
    exact (congrArg (P.app (G.obj x)) ((E.forward α).natural p t)).trans (P.natural (G.map p) _)

theorem identify_app (x : A) (v : E.fiber (F.obj x)) :
    (E.identify α P).app x v = P.app (G.obj x) (E.parallel (α.app x) v) := rfl

theorem identify_class (a : E.H) (h : P.pushH (E.pullH σ a) = a) :
    (E.identify α P).pushH (E.pullH F a) = E.pullH G a := by
  let Q : ((E.pull σ).pull G).Flat (E.pull G) := {
    app := fun x => P.app (G.obj x)
    natural := fun p t => P.natural (G.map p) t }
  have e : (E.identify α P).pushH (E.pullH F a) =
      Q.pushH ((E.forward α).pushH (E.pullH F a)) := by
    obtain ⟨b,rfl⟩ := E.class_surjective a
    rfl
  have c : E.pullH (G ⋙ σ) a = (E.pull σ).pullH G (E.pullH σ a) := by
    obtain ⟨b,rfl⟩ := E.class_surjective a
    rfl
  rw [e,E.prism_class,c]
  refine Eq.trans ?_ (congrArg (E.pullH G) h)
  obtain ⟨b,rfl⟩ := E.class_surjective a
  rfl

end LeanK6.Divisibility.Orbifold.LocalSystem
end
