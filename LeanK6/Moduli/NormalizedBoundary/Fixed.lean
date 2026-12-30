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

public import LeanK6.Moduli.NormalizedBoundary.Stack
public import LeanK6.Moduli.NormalizedBoundary.Chosen
public import LeanK6.Moduli.NormalizedBoundary.Morphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

abbrev Points (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :=
  (stack m r).space.fiber S.unop

def Fixed (D : Cut m) (W : Ambient m r S) : Prop :=
  ∃ X : Points m r S, (over m r S).obj X = W ∧
    Object.components X = Components.oneAt S.unop D

theorem fixed_iff (D : Cut m) (W : Ambient m r S) :
    Fixed D W ↔ OnCut D W := by
  constructor
  · rintro ⟨X,rfl,h⟩
    exact Object.onCut X h
  intro h
  exact ⟨chosen D W h,rfl,rfl⟩

theorem fixed_unique {D : Cut m} {W : Ambient m r S} (h : Fixed D W) :
    ∃! X : Points m r S, (over m r S).obj X = W ∧
      Object.components X = Components.oneAt S.unop D := by
  obtain ⟨X,hX⟩ := h
  refine ⟨X,hX,fun Y hY => ?_⟩
  have b : ∀ A B : Object m r S, A.obj = B.obj → A.components = B.components → A = B := by
    rintro ⟨W,e,_⟩ ⟨W',e',_⟩
    dsimp
    rintro rfl rfl
    rfl
  exact b Y X (hY.1.trans hX.1.symm) (hY.2.trans hX.2.symm)

def fixedObject {D : Cut m} {W : Ambient m r S} (h : Fixed D W) : Object m r S :=
  chosen D W ((fixed_iff D W).mp h)

theorem fixed_local (X : Points m r S) :
    ∃ P : Sieve S, P ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), P f →
      ∃ D, Object.components (Object.restrict X f) = Components.oneAt T.unop D ∧
        Fixed D ((Object.obj X).restrict f) := by
  obtain ⟨P,hP,k⟩ := Object.locally_onCut X
  refine ⟨P,hP,?_⟩
  intro T f h
  obtain ⟨D,e,a⟩ := k f h
  exact ⟨D,e,(fixed_iff D _).mpr a⟩

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
