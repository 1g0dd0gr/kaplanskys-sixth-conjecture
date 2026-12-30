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

public import LeanK6.Moduli.Stacks.Orbifolds.Lemma41

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.CanonicalForms
open CategoryTheory
universe u v w r s

variable {A : Type u} [Groupoid.{v} A] {Z : Type r} [Groupoid.{s} Z]

structure Restriction (H : CanonicalForms.{u,v,w} A) (Z : Type r) [Groupoid.{s} Z] where
  map : A ⥤ Z
  pullback : ∀ (E : LocalSystem Z), E.Semisimple → E.H → H.Form (E.pull map)
  semisimple : ∀ (E : LocalSystem Z), E.Semisimple → (E.pull map).Semisimple
  canonical : ∀ (E : LocalSystem Z) (s : E.Semisimple) (a : E.H),
    pullback E s a = H.representative _ (semisimple E s) (E.pullH map a)

def restrictions (H : CanonicalForms A) (Z : Type r) [Groupoid.{s} Z] :
    H.Family (InducedCategory (A ⥤ Z) (Restriction.map (H:=H))) Z where
  map := inducedFunctor Restriction.map
  pullback d := d.pullback
  semisimple d := d.semisimple
  canonical d := d.canonical

namespace Restriction

variable {H : CanonicalForms A} (f g : H.Restriction Z) (E : LocalSystem Z)
    (ss : E.Semisimple) (a : E.H)

theorem transport (P : (E.pull f.map).Flat (E.pull g.map))
    (e : P.pushH (E.pullH f.map a) = E.pullH g.map a) :
    g.pullback E ss a = H.push P (f.pullback E ss a) :=
  H.transport E a (f.semisimple E ss) (g.semisimple E ss)
    (f.canonical E ss a) (g.canonical E ss a) P e

theorem homotopy (α : f.map ⟶ g.map) :
    g.pullback E ss a = H.push (E.forward α) (f.pullback E ss a) :=
  ((H.restrictions Z).lemma_4_1 E ss a (d:=f) (d':=g) (InducedCategory.homMk α)).2.2

end Restriction

end LeanK6.Divisibility.Orbifold.CanonicalForms
end
