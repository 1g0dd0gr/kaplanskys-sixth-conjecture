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

public import LeanK6.Rigidity.BoundaryForms.Flat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms

namespace Chart

variable {A B X : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} X]
    {E L M : LocalSystem A}

def compose (P : E.Flat L) (Q : L.Flat M) : E.Flat M where
  app x := (Q.app x).comp (P.app x)
  natural {x y} a z := by
    simp only [LinearMap.comp_apply,P.natural,Q.natural]

theorem composeH (P : E.Flat L) (Q : L.Flat M) (c : E.H) :
    (compose P Q).pushH c = Q.pushH (P.pushH c) := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  rfl

theorem compose_pull (F : B ⥤ A) (G : A ⥤ X) (T : LocalSystem X) (c : T.H) :
    (T.pull G).pullH F (T.pullH G c) = T.pullH (F ⋙ G) c := by
  obtain ⟨b,rfl⟩ := T.class_surjective c
  rfl

theorem cancel (T : LocalSystem X) {F G : B ⥤ X} (α : F ⟶ G) (c : (T.pull F).H) :
    (T.backward α).pushH ((T.forward α).pushH c) = c := by
  obtain ⟨b,rfl⟩ := (T.pull F).class_surjective c
  apply congrArg (T.pull F).classOf
  exact Subtype.ext (funext fun x => funext fun y => funext fun u =>
    T.backward_forward α x (b.val x y u))

variable (R : Resolution B A) (P : (E.pull R.proj).Flat (L.pull R.proj))

def descendMap : E.Flat L :=
  compose (compose (E.backward R.sectionIso) (P.restrict R.sectionMap)) (L.forward R.sectionIso)

theorem descend_app (x : B) (v : E.fiber (R.proj.obj x)) :
    (descendMap R P).app (R.proj.obj x) v = P.app x v := by
  have e := P.natural (R.liftIdentity x) v
  change P.app _ (E.T (R.proj.map (R.liftIdentity x)) v) =
    L.T (R.proj.map (R.liftIdentity x)) (P.app x v) at e
  rw [R.proj_identity] at e
  exact (congrArg (L.parallel (eqToHom (R.over (R.proj.obj x)))) e).trans (L.parallel_T _ _)

theorem descend_class (c : E.H) (d : L.H)
    (eq : P.pushH (E.pullH R.proj c) = L.pullH R.proj d) :
    (descendMap R P).pushH c = d := by
  apply R.injectiveH L
  rw [← eq]
  obtain ⟨b,rfl⟩ := E.class_surjective c
  apply congrArg (L.pull R.proj).classOf
  exact Subtype.ext (funext fun x => funext fun y => funext fun u =>
    descend_app R P x (b.val _ _ (R.proj.map u)))

theorem descend_bijective (h : ∀ x, Function.Bijective (P.app x)) :
    ∀ y, Function.Bijective ((descendMap R P).app y) := by
  intro y
  obtain ⟨x,rfl⟩ := R.onto y
  exact (show (descendMap R P).app (R.proj.obj x) = P.app x from
    LinearMap.ext (descend_app R P x)).symm ▸ h x

variable {Y : Type} [Groupoid.{0} Y] {F : A ⥤ B} {G : A ⥤ X} {s : B ⥤ Y} {t : X ⥤ Y}
    {U : LocalSystem Y} {T : LocalSystem X} (α : F ⋙ s ⟶ G ⋙ t) (D : (U.pull t).Flat T)

def transfer : ((U.pull s).pull F).Flat (T.pull G) :=
  compose (U.forward α) (D.restrict G)

theorem transferClass (c : U.H) :
    (transfer α D).pushH ((U.pull s).pullH F (U.pullH s c)) =
      T.pullH G (D.pushH (U.pullH t c)) := by
  have e := U.prism_class α c
  rw [← compose_pull,← compose_pull] at e
  exact (composeH (U.forward α) (D.restrict G) _).trans
    ((congrArg (D.restrict G).pushH e).trans (D.restrictH G _).symm)

end Chart


end LeanK6.Divisibility.RootForms
end
