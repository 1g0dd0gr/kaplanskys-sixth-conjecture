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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchDomain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed

namespace Normal

variable {a b c : Framed m r S} {d e : Framed m r T}

def map (x : Normal a) (y : Normal b) (p : a ⟶ b) : x.obj ⟶ y.obj :=
  x.transition y (𝟙 S) p

theorem map_id (x : Normal a) : x.map x (𝟙 _) = 𝟙 x.obj := x.transition_id

theorem map_comp (x : Normal a) (y : Normal b) (z : Normal c)
    (p : a ⟶ b) (q : b ⟶ c) : x.map y p ≫ y.map z q = x.map z (p ≫ q) := by
  have h := x.transition_comp y z (𝟙 S) (𝟙 S) p q
  rw [Atlas.unit,res_refl] at h
  exact h

theorem square (x : Normal a) (y : Normal b) (u : Normal d) (v : Normal e) (f : T ⟶ S)
    (p : a ⟶ b) (q : d ⟶ e) (k : a.pull f ⟶ d) (g : b.pull f ⟶ e)
    (h : res f p ≫ g = k ≫ q) :
    (roots m r).map f (x.map y p) ≫ y.transition v f g =
      x.transition u f k ≫ u.map v q := by
  have t := x.transition_comp y v (𝟙 S) f p g
  have w := x.transition_comp u v f (𝟙 T) k q
  rw [Atlas.unit,res_refl] at w
  exact t.trans ((congrArg (x.transition v f) h).trans w.symm)

end Normal

namespace Rule
variable {A B : Atlas} (F : Rule A B m r) {X X' : Section A S} {Y Y' : Section B S}

def raw (p : X.Hom X') (q : Y.Hom Y') (f : T ⟶ S)
    (x : X.domain f) (y : Y.domain f) (x' : X'.domain f) (y' : Y'.domain f) :
    F.obj (X.obj f x) (Y.obj f y) ⟶ F.obj (X'.obj f x') (Y'.obj f y') :=
  F.map (p.app f x x') (q.app f y y')

omit [NeZero r] in
theorem raw_natural (p : X.Hom X') (q : Y.Hom Y') (f : T ⟶ S)
    (x : X.domain f) (y : Y.domain f) (x' : X'.domain f) (y' : Y'.domain f) (g : U ⟶ T) :
    res g (F.raw p q f x y x' y') ≫ F.change X' Y' f x' y' g =
      F.change X Y f x y g ≫ F.raw p q (g ≫ f)
        (X.domain.downward_closed x g) (Y.domain.downward_closed y g)
        (X'.domain.downward_closed x' g) (Y'.domain.downward_closed y' g) := by
  rw [raw,raw,change,change,via,via,← Category.assoc,F.natural,Category.assoc,Category.assoc,
    ← F.map_comp,← F.map_comp,p.natural,q.natural]

def outputHom (p : X.Hom X') (q : Y.Hom Y') :
    (F.output X Y).Hom (F.output X' Y') where
  app f h h' := (F.selected X Y f h).map (F.selected X' Y' f h')
    (F.raw p q f (F.left _ _ f h) (F.right _ _ f h) (F.left _ _ f h') (F.right _ _ f h'))
  natural f h h' g := Normal.square _ _ _ _ g _ _ _ _
    (F.raw_natural p q f (F.left _ _ f h) (F.right _ _ f h)
      (F.left _ _ f h') (F.right _ _ f h') g)

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
