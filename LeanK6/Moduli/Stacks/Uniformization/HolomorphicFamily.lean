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

public import LeanK6.Moduli.Stacks.Uniformization.AnalyticModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory Orbifold
open LeanK6.PeriodMaps.Harmonic

universe u v r s p q w
variable {X : Type u} [Groupoid.{v} X] {Z : Type r} [Groupoid.{s} Z]

namespace Model
open scoped CategoryTheory.Prod

namespace Slice

variable {A : Model X} {B : Model Z} {f g : X ⥤ Z}

def restriction (h : A.Slice B f) : A.forms.Restriction Z where
  map := f
  pullback E s a := h.pull E s a
  semisimple E s := h.semisimple E s
  canonical E s a := h.canonical E s a

theorem transport (h : A.Slice B f) (k : A.Slice B g)
    (E : LocalSystem Z) (s : E.Semisimple) (a : E.H) (α : f ⟶ g) :
    let P := E.forward α
    (∀ x v, P.app x v = E.parallel (α.app x) v) ∧
    (∃ Q : (E.pull g).Flat (E.pull f),
      (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v)) ∧
    k.pull E s a = A.coefficientMap P (h.pull E s a) :=
  (A.forms.restrictions Z).lemma_4_1 E s a (d:=h.restriction) (d':=k.restriction)
    (InducedCategory.homMk α)

end Slice

structure HolomorphicFamily (A : Model X) (D : Type p) [Groupoid.{q} D] (B : Model Z) where
  map : X × D ⥤ Z
  lift : ∀ d, A.Slice B (atPoint map d)

namespace HolomorphicFamily

variable {A : Model X} {B : Model Z} {D : Type p} [Groupoid.{q} D]
    (f : A.HolomorphicFamily D B) (E : LocalSystem Z) (s : E.Semisimple) (a : E.H)
    {d d' : D} (γ : d ⟶ d')

theorem transport :
    let P := E.forward (alongPath f.map γ)
    (∀ x v, P.app x v = E.parallel (f.map.map (𝟙 x ×ₘ γ)) v) ∧
    (∃ Q : (E.pull (atPoint f.map d')).Flat (E.pull (atPoint f.map d)),
      (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v)) ∧
    (f.lift d').pull E s a = A.coefficientMap P ((f.lift d).pull E s a) :=
  (f.lift d).transport (f.lift d') E s a (alongPath f.map γ)

end HolomorphicFamily

end Model

end LeanK6.Divisibility.Uniformization
end
