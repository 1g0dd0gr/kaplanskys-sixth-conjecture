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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleHom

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

namespace Atlas.Descent
variable {A : Atlas} [A.Prestack] {ι : Type*} {X : ι → Site} {r : ∀ i, X i ⟶ S}

structure Piece (D : A.Descent r) (q : T ⟶ S) where
  index : ι
  base : T ⟶ X index
  eq : base ≫ r index = q
  mem : (part D index).domain base

namespace Piece
variable {D : A.Descent r} {q : T ⟶ S} (x y z : Piece D q)

def obj : A.Obj T := (part D x.index).obj x.base x.mem

def pull (g : U ⟶ T) : Piece D (g ≫ q) where
  index := x.index
  base := g ≫ x.base
  eq := congrArg (g ≫ ·) x.eq
  mem := (part D x.index).domain.downward_closed x.mem g

theorem pull_id : x.pull (𝟙 T) = x := rfl

theorem pull_comp (g : U ⟶ T) (h : V ⟶ U) : (x.pull g).pull h = x.pull (h ≫ g) := rfl

def across : x.obj ⟶ y.obj :=
  (trans D q x.base y.base x.eq y.eq).app (𝟙 T) x.mem y.mem

@[simp] theorem across_id : x.across x = 𝟙 x.obj := by
  unfold across
  rw [trans_id]
  rfl

theorem across_comp : x.across y ≫ y.across z = x.across z := by
  have a := Section.app_comp (trans D q x.base y.base x.eq y.eq)
    (trans D q y.base z.base y.eq z.eq) (𝟙 T) x.mem y.mem z.mem
  rw [trans_comp] at a
  exact a.symm

def vertical (g : U ⟶ T) : x.obj.pull g ⟶ (x.pull g).obj :=
  (part D x.index).change x.base x.mem g

@[simp] theorem vertical_id : x.vertical (𝟙 T) = 𝟙 _ :=
  (part D x.index).self x.base x.mem

theorem vertical_comp (g : U ⟶ T) (h : V ⟶ U) :
    A.map h (x.vertical g) ≫ (x.pull g).vertical h = x.vertical (h ≫ g) :=
  (part D x.index).cocycle x.base x.mem g h

theorem across_natural (g : U ⟶ T) :
    A.map g (x.across y) ≫ y.vertical g = x.vertical g ≫ (x.pull g).across (y.pull g) := by
  have e := (trans D q x.base y.base x.eq y.eq).natural (𝟙 T) x.mem y.mem g
  have h := restrict_trans D q x.base y.base x.eq y.eq g
  have b := congrArg (fun p : (part D x.index).restrict (g ≫ x.base) ⟶
      (part D y.index).restrict (g ≫ y.base) => p.app (𝟙 U) (x.pull g).mem (y.pull g).mem) h
  exact e.trans (congrArg (x.vertical g ≫ ·) b)

def along (g : U ⟶ T) (w : Piece D (g ≫ q)) : x.obj.pull g ⟶ w.obj :=
  x.vertical g ≫ (x.pull g).across w

@[simp] theorem along_id : x.along (𝟙 T) x = 𝟙 x.obj := by
  exact ((congrArg (· ≫ x.across x) x.vertical_id).trans (Category.id_comp _)).trans x.across_id

theorem along_comp (g : U ⟶ T) (w : Piece D (g ≫ q)) (h : V ⟶ U) (v : Piece D ((h ≫ g) ≫ q)) :
    A.map h (x.along g w) ≫ w.along h v = x.along (h ≫ g) v := by
  unfold along
  rw [A.map_comp,Category.assoc,← Category.assoc (A.map h ((x.pull g).across w)),
    across_natural,Category.assoc,across_comp,← Category.assoc (A.map h (x.vertical g)),x.vertical_comp]
  rfl

end Piece
end Atlas.Descent

end LeanK6.Divisibility.RootComparison.Etale
end
