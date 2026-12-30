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

public import LeanK6.Moduli.Stacks.Orbifolds.CanonicalForms

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.CanonicalForms
open CategoryTheory
open scoped CategoryTheory.Prod

universe u v w r s p q

variable {A : Type u} [Groupoid.{v} A] {Z : Type r} [Groupoid.{s} Z]

def slices {D : Type p} [Groupoid.{q} D] (f : A × D ⥤ Z) : D ⥤ A ⥤ Z where
  obj d := atPoint f d
  map γ := alongPath f γ
  map_id d := by
    ext x
    exact f.map_id (x,d)
  map_comp {d e b} γ δ := by
    ext x
    change f.map (𝟙 x ×ₘ (γ ≫ δ)) = f.map (𝟙 x ×ₘ γ) ≫ f.map (𝟙 x ×ₘ δ)
    rw [← f.map_comp]
    exact congrArg f.map (Prod.ext (Category.id_comp (𝟙 x)).symm rfl)

structure Family (H : CanonicalForms.{u,v,w} A) (D : Type p) [Category.{q} D]
    (Z : Type r) [Groupoid.{s} Z] where
  map : D ⥤ A ⥤ Z
  pullback : ∀ (d : D) (E : LocalSystem Z), E.Semisimple → E.H → H.Form (E.pull (map.obj d))
  semisimple : ∀ (d : D) (E : LocalSystem Z), E.Semisimple → (E.pull (map.obj d)).Semisimple
  canonical : ∀ (d : D) (E : LocalSystem Z) (s : E.Semisimple) (a : E.H),
    pullback d E s a = H.representative _ (semisimple d E s) (E.pullH (map.obj d) a)

namespace Family

variable {D : Type p} [Category.{q} D] {H : CanonicalForms A} (f : H.Family D Z) (E : LocalSystem Z)
    (ss : E.Semisimple) (a : E.H) {d d' : D} (γ : d ⟶ d')

def parallel : (E.pull (f.map.obj d)).Flat (E.pull (f.map.obj d')) :=
  E.forward (f.map.map γ)

theorem lemma_4_1 :
    let P := f.parallel E γ
    (∀ x v, P.app x v = E.parallel ((f.map.map γ).app x) v) ∧
    (∃ Q : (E.pull (f.map.obj d')).Flat (E.pull (f.map.obj d)),
      (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v)) ∧
    f.pullback d' E ss a = H.push P (f.pullback d E ss a) := by
  have s := f.semisimple d E ss
  have t := f.semisimple d' E ss
  exact ⟨fun _ _ => rfl,
    ⟨E.backward (f.map.map γ),E.backward_forward _,E.forward_backward _⟩,
    H.along E a s t (f.canonical d E ss a) (f.canonical d' E ss a) (f.map.map γ)⟩

end Family

end LeanK6.Divisibility.Orbifold.CanonicalForms
end
