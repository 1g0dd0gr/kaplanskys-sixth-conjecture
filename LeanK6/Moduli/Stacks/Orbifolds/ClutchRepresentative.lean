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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchDescent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]

def LocalSystem.Flat.restrict {E L : LocalSystem B} (P : E.Flat L) (F : A ⥤ B) :
    (E.pull F).Flat (L.pull F) where
  app x := P.app (F.obj x)
  natural p := P.natural (F.map p)

theorem LocalSystem.Flat.restrictH {E L : LocalSystem B} (P : E.Flat L) (F : A ⥤ B) (c : E.H) :
    L.pullH F (P.pushH c) = (P.restrict F).pushH (E.pullH F c) := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  rfl

theorem Representatives.Admissible.comp {a : Representatives A} {b : Representatives B}
    {d : Representatives D} {F : A ⥤ B} {G : B ⥤ D}
    (hf : a.Admissible b F) (hg : b.Admissible d G) : a.Admissible d (F ⋙ G) where
  semisimple E ss := hf.semisimple _ (hg.semisimple E ss)
  pull E ss c := by
    obtain ⟨z,rfl⟩ := E.class_surjective c
    exact (hf.pull _ (hg.semisimple E ss) (E.pullH G (E.classOf z))).trans
      (congrArg ((E.pull G).pullZ F) (hg.pull E ss (E.classOf z)))

namespace Resolution

structure Normalized (R : Resolution A B) where
  rep : Representatives A
  zero : ∀ (E : LocalSystem B) (ss : E.Semisimple) (c : E.H) (x : A),
    (rep.lift (E.pull R.proj) (R.pull_semisimple E ss) (E.pullH R.proj c)).val _ _
      (R.liftIdentity x) = 0

namespace Normalized

variable {R : Resolution A B} (N : Normalized R)

def lift (E : LocalSystem B) (ss : E.Semisimple) : E.H →ₗ[ℂ] E.Z :=
  (R.descend E).comp ((N.rep.lift (E.pull R.proj) (R.pull_semisimple E ss)).comp
    (E.pullH R.proj))

theorem recover (E : LocalSystem B) (ss : E.Semisimple) (c : E.H) :
    E.pullZ R.proj (N.lift E ss c) =
    N.rep.lift (E.pull R.proj) (R.pull_semisimple E ss) (E.pullH R.proj c) :=
  R.recover E _ (N.zero E ss c)

def downstairs : Representatives B where
  lift E ss := N.lift E ss
  represents E ss c := R.descend_class E _ c (N.rep.represents _ (R.pull_semisimple E ss) _)
  natural {E L} P ss tt c := by
    apply R.injectiveZ L
    rw [N.recover,P.restrictH,N.rep.natural]
    exact congrArg (P.restrict R.proj).pushZ (N.recover E ss c).symm

theorem admissible : N.rep.Admissible N.downstairs R.proj where
  semisimple := R.pull_semisimple
  pull E ss c := (N.recover E ss c).symm

theorem reflect {d : Representatives D} {F : B ⥤ D} (h : N.rep.Admissible d (R.proj ⋙ F)) :
    N.downstairs.Admissible d F where
  semisimple E ss := R.restore_semisimple (E.pull F) (h.semisimple E ss)
  pull E ss c := by
    apply R.injectiveZ (E.pull F)
    obtain ⟨z,rfl⟩ := E.class_surjective c
    exact (N.recover _ (R.restore_semisimple (E.pull F) (h.semisimple E ss))
      (E.pullH F (E.classOf z))).trans (h.pull E ss (E.classOf z))

theorem descend_map {C : Type} [Groupoid.{0} C] {S : Resolution C D} (M : Normalized S)
    {F : B ⥤ D} {G : A ⥤ C} (sq : G ⋙ S.proj = R.proj ⋙ F)
    (hg : N.rep.Admissible M.rep G) : N.downstairs.Admissible M.downstairs F :=
  N.reflect (sq ▸ (hg.comp M.admissible))

end Normalized

end Resolution

end LeanK6.Divisibility.Orbifold
end
