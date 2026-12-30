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

public import LeanK6.Moduli.UniversalCurve.Fibers.ChangeTree

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

variable {m : ℕ} (hm : 2 ≤ m) {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable (sec : ∀ i, s i ≫ p = 𝟙 B)
variable (x : B ⟶ M m) (f : A ⟶ C m)
variable (u : IsPullback p f x (Models.projection hm))
variable (k : ∀ i, s i ≫ f = x ≫ Models.marking hm i)

structure StableFamily (hm : 2 ≤ m) (p : A ⟶ B)
    (s : Option (Fin m) → (B ⟶ A)) : Prop where
  proper : IsProper p.left
  flat : Flat p.left
  presentation : LocallyOfFinitePresentation p.left
  sections : ∀ i, s i ≫ p = 𝟙 B
  closed : ∀ i, IsClosedImmersion (s i).left
  separate : ∀ i j, i ≠ j → Disjoint (Set.range (s i).left) (Set.range (s j).left)
  smooth : ∀ i (a : B.left), SmoothCurveAt p.left ((s i).left a)
  fibers : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra ℂ K] (t : space (spec K) ⟶ B),
    Nonempty (RationalTree hm (Change.toBase p t) (Change.mark sections t))

theorem marking_disjoint (i j : Option (Fin m)) (h : i ≠ j) :
    Disjoint (Set.range (Models.marking hm i).left) (Set.range (Models.marking hm j).left) := by
  apply disjoint_of_sections (isSection hm i) (isSection hm j)
  intro Y _ v l
  have e := congrArg (sections hm Y) l
  rw [marked,marked] at e
  exact h (Universal.disjoint (S:=Y) hm (classify hm Y v) (Subtype.ext e))

include k in
theorem marking_disjoint_of (i j : Option (Fin m)) (h : i ≠ j) :
    Disjoint (Set.range (s i).left) (Set.range (s j).left) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,v⟩
  have l (i : Option (Fin m)) (y : B.left) :
      f.left ((s i).left y) = (Models.marking hm i).left (x.left y) :=
    congrArg (fun r : B ⟶ C m => r.left y) (k i)
  apply Set.disjoint_left.mp (marking_disjoint hm i j h) (Set.mem_range_self (x.left a))
  exact ⟨x.left b,(l j b).symm.trans ((congrArg f.left v).trans (l i a))⟩

include u k sec in
theorem StableFamily.of_cartesian : StableFamily hm p s := by
  have w := u.map (Over.forget _)
  have z : IsPullback p.left f.left x.left (Models.projection hm).left := w
  have o : IsProper p.left :=
    MorphismProperty.of_isPullback (P:=@IsProper) z.flip (projection_proper hm)
  exact {
    proper := o
    flat := MorphismProperty.of_isPullback (P:=@Flat) z.flip (Window.projection_flat hm)
    presentation := MorphismProperty.of_isPullback (P:=@LocallyOfFinitePresentation) z.flip
      (Window.projection_finitely_presented hm)
    sections := sec
    closed := fun i => closed_of_section _ (sec i)
    separate := marking_disjoint_of hm x f k
    smooth := by
      intro i a
      apply SmoothCurveAt.pull z
      rw [show f.left ((s i).left a) = (Models.marking hm i).left (x.left a)
        from congrArg (fun g : B ⟶ C m => g.left a) (k i)]
      exact marking_smooth hm i _
    fibers := fun K _ _ _ t => Change.tree hm sec x f u k t }

theorem universal_stable : StableFamily hm (Models.projection hm) (Models.marking hm) :=
  StableFamily.of_cartesian hm (isSection hm) (𝟙 _) (𝟙 _)
    (IsPullback.of_vert_isIso ⟨by simp⟩) (fun i => by simp)

theorem Pull.stable : StableFamily hm (Pull.π hm x) (Pull.mark hm x) :=
  StableFamily.of_cartesian hm (Pull.mark_base hm x) x (Pull.total hm x)
    (IsPullback.of_hasPullback _ _) (Pull.mark_total hm x)

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
