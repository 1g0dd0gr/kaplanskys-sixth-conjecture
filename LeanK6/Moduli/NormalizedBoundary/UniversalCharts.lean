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

public import LeanK6.Moduli.NormalizedBoundary.UniversalSystem

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

universe u

structure Charts (X : Base ⥤ᵖ Cat.{1,1}) where
  I : Type u
  base : I → Site
  obj : ∀ i, Test X (base i)
  [integral : ∀ i, IsDomain (base i).unop]

attribute [instance] Charts.integral

def chain (x : Test X S) (f : T ⟶ S) (g : U ⟶ T) :
    (res X (g ≫ f)).obj x ≅ (res X g).obj ((res X f).obj x) :=
  (Cat.Hom.toNatIso (X.mapComp f.op.toLoc g.op.toLoc)).app x

namespace Charts

variable (C : Charts X)

def Meet (i j : C.I) : Prop :=
  ∃ (S : Site) (_ : Nontrivial S.unop) (a : S ⟶ C.base i) (b : S ⟶ C.base j),
    Nonempty ((res X a).obj (C.obj i) ≅ (res X b).obj (C.obj j))

def Hit (x : Test X S) (f : T ⟶ S) (i : C.I) : Prop :=
  ∃ a : T ⟶ C.base i, Nonempty ((res X a).obj (C.obj i) ≅ (res X f).obj x)

variable {C} {x y : Test X S} {f : T ⟶ S} {i j : C.I}

theorem Hit.down (h : C.Hit x f i) (g : U ⟶ T) : C.Hit x (g ≫ f) i := by
  obtain ⟨a,⟨u⟩⟩ := h
  exact ⟨g ≫ a,⟨chain _ a g ≪≫ (res X g).mapIso u ≪≫ (chain x f g).symm⟩⟩

theorem Hit.comp {g : U ⟶ T} (h : C.Hit ((res X f).obj x) g i) : C.Hit x (g ≫ f) i := by
  obtain ⟨a,⟨u⟩⟩ := h
  exact ⟨a,⟨u ≪≫ (chain x f g).symm⟩⟩

theorem Hit.transport (h : C.Hit x f i) (e : x ≅ y) : C.Hit y f i := by
  obtain ⟨a,⟨u⟩⟩ := h
  exact ⟨a,⟨u ≪≫ (res X f).mapIso e⟩⟩

theorem Hit.meet [Nontrivial T.unop] (h : C.Hit x f i) (k : C.Hit x f j) : C.Meet i j := by
  obtain ⟨a,⟨u⟩⟩ := h
  obtain ⟨b,⟨v⟩⟩ := k
  exact ⟨T,inferInstance,a,b,⟨u ≪≫ v.symm⟩⟩

theorem Hit.arrow (h : C.Hit x f i) (F : X ⟶ (roots m r).diagram) :
    ∃ a : T ⟶ C.base i, Nonempty
      ((value F (C.obj i)).restrict a ⟶ (value F x).restrict f) := by
  obtain ⟨a,⟨u⟩⟩ := h
  exact ⟨a,⟨inv (change F _ a) ≫ (F.app (.mk (op T))).toFunctor.map u.hom ≫ change F x f⟩⟩

variable (C)

def sieve (x : Test X S) : Sieve S where
  arrows := fun {_} f => ∃ i, C.Hit x f i
  downward_closed := by
    rintro T U f ⟨i,h⟩ g
    exact ⟨i,h.down g⟩

def Covers : Prop := ∀ {S : Site} (x : Test X S), C.sieve x ∈ etaleTopology S

theorem hit_self (i : C.I) : C.Hit (C.obj i) (𝟙 _) i := ⟨𝟙 _,⟨Iso.refl _⟩⟩

end Charts
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
