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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchRule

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

namespace Rule
variable {A B : Atlas} (F : Rule A B m r) (X : Section A S) (Y : Section B S)

def change (f : T ⟶ S) (x : X.domain f) (y : Y.domain f) (g : U ⟶ T) :
    (F.obj (X.obj f x) (Y.obj f y)).pull g ⟶
      F.obj (X.obj (g ≫ f) (X.domain.downward_closed x g))
        (Y.obj (g ≫ f) (Y.domain.downward_closed y g)) :=
  F.via (x:=X.obj f x) (y:=Y.obj f y) g (X.change f x g) (Y.change f y g)

def domain : Sieve S where
  arrows := fun {_} f => ∃ x : X.domain f, ∃ y : Y.domain f, Nonempty (Normal (F.obj (X.obj f x) (Y.obj f y)))
  downward_closed := by
    rintro T U f ⟨x,y,⟨n⟩⟩ g
    exact ⟨X.domain.downward_closed x g,Y.domain.downward_closed y g,
      ⟨(n.pull g).adjust (F.change X Y f x y g)⟩⟩

theorem covers : F.domain X Y ∈ etaleTopology S := by
  apply etaleTopology.transitive (etaleTopology.intersection_covering X.cover Y.cover)
  rintro T f ⟨x,y⟩
  let p := F.obj (X.obj f x) (Y.obj f y)
  refine etaleTopology.superset_covering ?_ (Frame.covering (Z:=T) p.value)
  intro U g h
  obtain ⟨n⟩ := normalizes p g h
  exact ⟨X.domain.downward_closed x g,Y.domain.downward_closed y g,
    ⟨n.adjust (F.change X Y f x y g)⟩⟩

theorem left (f : T ⟶ S) (h : F.domain X Y f) : X.domain f := h.choose

theorem right (f : T ⟶ S) (h : F.domain X Y f) : Y.domain f := h.choose_spec.choose

def selected (f : T ⟶ S) (h : F.domain X Y f) :
    Normal (F.obj (X.obj f (F.left X Y f h)) (Y.obj f (F.right X Y f h))) :=
  Classical.choice h.choose_spec.choose_spec

omit [NeZero r] in
theorem change_id (f : T ⟶ S) (x : X.domain f) (y : Y.domain f) :
    F.change X Y f x y (𝟙 T) = 𝟙 _ := by
  rw [change,X.self,Y.self]
  exact F.via_id _ _

omit [NeZero r] in
theorem change_chain (f : T ⟶ S) (x : X.domain f) (y : Y.domain f) (g : U ⟶ T) (k : V ⟶ U) :
    res k (F.change X Y f x y g) ≫ F.change X Y (g ≫ f)
      (X.domain.downward_closed x g) (Y.domain.downward_closed y g) k =
      F.change X Y f x y (k ≫ g) := by
  rw [change,change,change,F.via_comp,X.cocycle,Y.cocycle]

def output : Section (roots m r) S where
  domain := F.domain X Y
  cover := F.covers X Y
  obj f h := (F.selected X Y f h).obj
  change f h g := (F.selected X Y f h).transition
    (F.selected X Y (g ≫ f) ((F.domain X Y).downward_closed h g)) g
    (F.change X Y f (F.left X Y f h) (F.right X Y f h) g)
  self f h := by
    rw [F.change_id]
    exact (F.selected X Y f h).transition_id
  cocycle f h g k := by
    rw [Normal.transition_comp,F.change_chain]
    rfl

theorem output_pull (f : T ⟶ S) :
    (F.output X Y).restrict f = F.output (X.restrict f) (Y.restrict f) := rfl

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
