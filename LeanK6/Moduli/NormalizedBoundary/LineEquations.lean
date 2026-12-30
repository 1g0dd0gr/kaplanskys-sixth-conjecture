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

public import LeanK6.Moduli.NormalizedBoundary.Equations
public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Zero
public import LeanK6.Moduli.RootStacks.Ratios.CharacterRes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 92000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ}
variable {S T U V : Site}

open RootAlgebra.Ratios

def Weighted (L : Line.Bundle m S) (e : Components (Cut m) S.unop) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (h : L.domain f) (D : Cut m),
    (e.pull f).val D * Line.coord (L.obj f h) (.inr D) = 0

namespace Weighted
variable {L M : Line.Bundle m S} {e : Components (Cut m) S.unop}

theorem local_of_cover {P : Sieve S} (hp : P ∈ etaleTopology S)
    (k : ∀ {T : Site} (f : T ⟶ S) (h : L.domain f), P f → ∀ D : Cut m,
      (e.pull f).val D * Line.coord (L.obj f h) (.inr D) = 0) :
    Weighted L e := by
  intro T f h D
  refine Frame.Transport.unique_scalar (etaleTopology.pullback_stable f hp) _ _ fun g hg => ?_
  rw [map_zero,map_mul,← Line.coord_pull,← Line.sections (L.change f h g) (.inr D),
    mul_left_comm]
  exact (congrArg (_ * ·) (k (g ≫ f) _ hg D)).trans (mul_zero _)

theorem stable (u : L ⟶ M) (k : Weighted L e) : Weighted M e := by
  refine local_of_cover L.cover fun f h' h D => ?_
  apply (Line.scalar u f h h' (.inr D)).isUnit.mul_right_inj.mp
  rw [mul_left_comm,Line.scalar_sections,k f h,mul_zero]

theorem restrict (f : T ⟶ S) (k : Weighted L e) : Weighted (L.restrict f) (e.pull f) :=
  fun g h D => k (g ≫ f) h D

theorem oneAt (D : Cut m) (L : Line.Bundle m S) :
    Weighted L (Components.oneAt S.unop D) ↔ Line.Vanishing (.inr D) L := by
  have k {T : Site} (f : T ⟶ S) (h : L.domain f) :
      (∀ E, ((Components.oneAt S.unop D).pull f).val E *
        Line.coord (L.obj f h) (.inr E) = 0) ↔
        Line.coord (L.obj f h) (.inr D) = 0 := by
    rw [Components.pull_oneAt]
    exact Components.oneAt_mul_iff D fun E => Line.coord (L.obj f h) (.inr E)
  constructor
  · intro p T f h
    exact (k f h).mp (p f h)
  · intro p T f h
    exact (k f h).mpr (p f h)

theorem branchwise (L : Line.Bundle m S) (e : Components (Cut m) S.unop) :
    Weighted L e ↔ ∀ {T : Site} (f : T ⟶ S) (D : Cut m), e.pull f = Components.oneAt T.unop D →
      Line.Vanishing (.inr D) (L.restrict f) := by
  constructor
  · intro h T f D p
    exact (oneAt _ _).mp (p ▸ h.restrict f)
  intro k
  refine local_of_cover e.covering ?_
  rintro T f h ⟨D,p⟩ E
  have v : Weighted (L.restrict f) (Components.oneAt T.unop D) := (oneAt _ _).mpr (k f D p)
  rw [p]
  have a := v (𝟙 T) h E
  exact a

variable [Fact (2 ≤ m)] [NeZero r]

theorem classify_iff (W : Ambient m r S) (e : Components (Cut m) S.unop) :
    Weighted ((Line.classifyAt m r S).obj W).right e ↔ Equations W e := by
  change Weighted ((Line.classify m r S).functor.obj W).right e ↔ _
  rw [Line.classify_right]
  constructor
  · intro h T f hf D
    rw [← Line.bundle_coord]
    exact h f hf D
  · intro h T f hf D
    rw [Line.bundle_coord]
    exact h f hf D

end Weighted

variable [Fact (2 ≤ m)] [NeZero r]

def LineSections (Z : Line.Roots m r S) (e : Components (Cut m) S.unop) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (D : Cut m), e.pull f = Components.oneAt T.unop D →
    Line.zeroLocus D ((Line.restrictRoots m r f).obj Z)

theorem line_iff_weighted (Z : Line.Roots m r S) (e : Components (Cut m) S.unop) :
    LineSections Z e ↔ Weighted Z.right e :=
  (Weighted.branchwise _ _).symm

theorem line_sections (W : Ambient m r S) (e : Components (Cut m) S.unop) :
    Equations W e ↔ LineSections ((Line.classifyAt m r S).obj W) e :=
  (Weighted.classify_iff W e).symm.trans (line_iff_weighted _ _).symm

theorem line_restrict {Z : Line.Roots m r S} {e : Components (Cut m) S.unop}
    (f : T ⟶ S) (h : LineSections Z e) :
    LineSections ((Line.restrictRoots m r f).obj Z) (e.pull f) :=
  fun g D k => h (g ≫ f) D k

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
