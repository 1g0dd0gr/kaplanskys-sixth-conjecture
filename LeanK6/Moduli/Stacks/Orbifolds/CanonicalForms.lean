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

public import LeanK6.Moduli.Stacks.Orbifolds.Prism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold
open CategoryTheory

universe u v w r s

structure CanonicalForms (A : Type u) [Groupoid.{v} A] where
  Form : LocalSystem A → Type w
  representative : ∀ E : LocalSystem A, E.Semisimple → E.H → Form E
  push : ∀ {E L : LocalSystem A}, E.Flat L → Form E → Form L
  natural : ∀ {E L : LocalSystem A} (P : E.Flat L) (s : E.Semisimple) (t : L.Semisimple) (a : E.H),
    representative L t (P.pushH a) = push P (representative E s a)

namespace CanonicalForms

variable {A : Type u} {Z : Type r} [Groupoid.{v} A] [Groupoid.{s} Z]
    (H : CanonicalForms A) {F G : A ⥤ Z} (E : LocalSystem Z) (a : E.H)
    (s : (E.pull F).Semisimple) (t : (E.pull G).Semisimple)
    {η : H.Form (E.pull F)} {θ : H.Form (E.pull G)}
    (atF : η = H.representative _ s (E.pullH F a))
    (atG : θ = H.representative _ t (E.pullH G a))

include atF atG

theorem transport (P : (E.pull F).Flat (E.pull G))
    (h : P.pushH (E.pullH F a) = E.pullH G a) :
    θ = H.push P η := by
  rw [atF,atG,← h,H.natural]

theorem along (p : F ⟶ G) :
    θ = H.push (E.forward p) η :=
  H.transport E a s t atF atG (E.forward p) (E.prism_class p a)

end CanonicalForms

end LeanK6.Divisibility.Orbifold
end
