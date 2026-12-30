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

public import LeanK6.Moduli.Stacks.Uniformization.Restriction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Uniformization.Normal.Analytic
open CategoryTheory Orbifold

universe u v r w

variable {A B : Orbifold.Atlas} {D : Normal A} {K : Normal B} {φ : A.Orb ⥤ B.Orb}
    (h : D.Analytic K φ) {X : Type u} [Groupoid.{v} X] {Z : Type r} [Groupoid.{w} Z]
    (p : A.Orb ⥤ X) (q : B.Orb ⥤ Z) (f : X ⥤ Z)

theorem comparison (α : φ ⋙ q ⟶ p ⋙ f) (E : LocalSystem Z) (s : (E.pull q).Semisimple)
    (a : E.H) (t : ((E.pull f).pull p).Semisimple) :
    D.harmonic ((E.pull f).pull p) t ((E.pull f).pullH p (E.pullH f a)) =
      D.coefficientMap (E.forward α) (h.restriction (E.pull q) s (E.pullH q a)) := by
  rw [h.canonical]
  apply Subtype.ext
  have e : (E.forward α).pushH ((E.pull q).pullH φ (E.pullH q a)) =
      (E.pull f).pullH p (E.pullH f a) := by
    obtain ⟨b,rfl⟩ := E.class_surjective a
    exact E.prism_class α (E.classOf b)
  exact (congrArg (D.omega _ t) e.symm).trans
    (D.natural (E.forward α) (h.admissible.semisimple _ s) t _)

theorem comparison_reverse (α : p ⋙ f ⟶ φ ⋙ q) (E : LocalSystem Z) (s : (E.pull q).Semisimple)
    (a : E.H) (t : ((E.pull f).pull p).Semisimple) :
    h.restriction (E.pull q) s (E.pullH q a) = D.coefficientMap (E.forward α)
      (D.harmonic ((E.pull f).pull p) t ((E.pull f).pullH p (E.pullH f a))) := by
  let β := NatIso.ofComponents (F:=p ⋙ f) (G:=φ ⋙ q) (fun x => asIso (α.app x))
    (fun _ => α.naturality _)
  have cancel (x : A.Orb) (v : E.fiber ((φ ⋙ q).obj x)) :
      E.parallel (β.hom.app x) (E.parallel (β.inv.app x) v) = v := by
    rw [← E.parallel_comp,β.inv_hom_id_app x]
    simpa only [E.id] using E.parallel_T (𝟙 _) v
  rw [h.comparison p q f β.inv E s a t]
  apply Subtype.ext
  funext x
  exact LinearMap.ext fun v => (cancel x _).symm

end LeanK6.Divisibility.Uniformization.Normal.Analytic
end
