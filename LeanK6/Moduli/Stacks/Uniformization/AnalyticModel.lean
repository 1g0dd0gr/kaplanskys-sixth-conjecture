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

public import LeanK6.Moduli.Stacks.Uniformization.Model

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

variable (A : Model X) {B : Model Z} {f : X ⥤ Z}

theorem part (E : LocalSystem X) (s : E.Semisimple) (i : A.I) :
    (E.pull (A.proj i)).Semisimple := by
  have := A.full i
  exact fun x => (s _).onto (f := (A.proj i).mapVertexGroup x)
    (fun g => (A.proj i).map_surjective g)

theorem semisimple_of_parts (E : LocalSystem X) (s : ∀ i, (E.pull (A.proj i)).Semisimple) :
    E.Semisimple := by
  intro x
  obtain ⟨i,u,⟨l⟩⟩ := A.covers x
  have := A.full i
  have hu : Semisimple (E.monodromy ((A.proj i).obj u)) := by
    intro W a
    obtain ⟨U,c,t⟩ := s i u W (fun g => a ((A.proj i).map g))
    refine ⟨U,c,fun g => ?_⟩
    obtain ⟨g,rfl⟩ := (A.proj i).map_surjective g
    exact t g
  let e := (Groupoid.vertexGroupIsomOfMap l).symm
  refine (hu.onto (f := e.toMonoidHom) e.surjective).transport (E.parallel l) ?_
  intro g v
  change E.parallel l (E.T (l ≫ g ≫ Groupoid.inv l) v) = E.T g (E.T (Groupoid.inv l) v)
  rw [E.comp,E.parallel_T,E.comp]

def harmonic (E : LocalSystem X) (s : E.Semisimple) (a : E.H) : A.Section E :=
  fun i => (A.normal i).harmonic _ (A.part E s i) (E.pullH (A.proj i) a)

def restrictFlat {E L : LocalSystem X} (P : E.Flat L) (i : A.I) :
    (E.pull (A.proj i)).Flat (L.pull (A.proj i)) where
  app x := P.app ((A.proj i).obj x)
  natural p v := P.natural ((A.proj i).map p) v

def coefficientMap {E L : LocalSystem X} (P : E.Flat L) (ω : A.Section E) : A.Section L :=
  fun i => (A.normal i).coefficientMap (A.restrictFlat P i) (ω i)

theorem natural {E L : LocalSystem X} (P : E.Flat L)
    (s : E.Semisimple) (t : L.Semisimple) (a : E.H) :
    A.harmonic L t (P.pushH a) = A.coefficientMap P (A.harmonic E s a) := by
  obtain ⟨b,rfl⟩ := E.class_surjective a
  funext i
  apply Subtype.ext
  exact (A.normal i).natural (A.restrictFlat P i)
    (A.part E s i) (A.part L t i) (E.pullH (A.proj i) (E.classOf b))

def forms : CanonicalForms X where
  Form := A.Section
  representative := A.harmonic
  push := fun P => A.coefficientMap P
  natural := fun P s t a => A.natural P s t a

variable {A}

namespace Slice
variable (h : A.Slice B f) (E : LocalSystem Z) (s : E.Semisimple) (a : E.H)

include h s in
theorem semisimple : (E.pull f).Semisimple := by
  apply A.semisimple_of_parts
  intro i x
  have w := (h i).analytic.admissible.semisimple _ (B.part E s (h i).target)
  exact (w x).transport (E.parallel ((h i).square.app x))
    (fun p v => (E.forward (h i).square).natural p v)

def pull : A.Section (E.pull f) := fun i =>
  (A.normal i).coefficientMap (E.forward (h i).square)
    ((h i).analytic.restriction (E.pull (B.proj (h i).target))
      (B.part E s (h i).target) (E.pullH (B.proj (h i).target) a))

theorem canonical :
    h.pull E s a = A.harmonic (E.pull f) (h.semisimple E s) (E.pullH f a) := by
  funext i
  exact ((h i).analytic.comparison (A.proj i) (B.proj (h i).target) f (h i).square E
    (B.part E s (h i).target) a (A.part (E.pull f) (h.semisimple E s) i)).symm

theorem evaluate (i : A.I) (x : (A.chart i).Orb)
    (w : Normal.Branch (A.normal i) (B.normal (h i).target) (h i).map x) (v : (A.normal i).E) :
    (h.pull E s a i).val x v =
      E.parallel ((h i).square.app x)
        ((E.pull (B.proj (h i).target)).T w.arrow
          ((B.harmonic E s a (h i).target).val w.point (w.tangent v))) :=
  congrArg (E.parallel ((h i).square.app x)) ((h i).analytic.formula _ _ _ w v)

end Slice

end Model

end LeanK6.Divisibility.Uniformization
end
