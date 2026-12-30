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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Site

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

structure Coordinates {I : Type} (C : I → Site) (S : Site) where
  index : I
  point : S ⟶ C index

namespace Coordinates
variable {I : Type} {C : I → Site} (x : Coordinates C S)

def pull (f : T ⟶ S) : Coordinates C T := ⟨x.index,f ≫ x.point⟩

theorem pull_id : x.pull (𝟙 S) = x := rfl
theorem pull_comp (f : T ⟶ S) (g : U ⟶ T) : (x.pull f).pull g = x.pull (g ≫ f) := rfl

end Coordinates

structure Atlas where
  I : Type
  C : I → Site
  [cat : ∀ S, Groupoid.{0} (Coordinates C S)]
  map : ∀ {S T : Site} (f : T ⟶ S) {x y : Coordinates C S}, (x ⟶ y) → (x.pull f ⟶ y.pull f)
  map_id : ∀ {S T : Site} (f : T ⟶ S) (x : Coordinates C S), map f (𝟙 x) = 𝟙 _
  map_comp : ∀ {S T : Site} (f : T ⟶ S) {x y z : Coordinates C S} (a : x ⟶ y) (b : y ⟶ z),
    map f (a ≫ b) = map f a ≫ map f b
  unit : ∀ {S : Site} {x y : Coordinates C S} (a : x ⟶ y), map (𝟙 S) a = a
  chain : ∀ {S T U : Site} (f : T ⟶ S) (g : U ⟶ T) {x y : Coordinates C S} (a : x ⟶ y),
    map g (map f a) = map (g ≫ f) a

attribute [instance] Atlas.cat

namespace Atlas
variable (A : Atlas)

abbrev Obj (S : Site) := Coordinates A.C S

structure Compatible (R : Sieve S) (x y : A.Obj S) where
  app : ∀ {T : Site} (f : T ⟶ S), R f → (x.pull f ⟶ y.pull f)
  res : ∀ {T U : Site} (f : T ⟶ S) (hf : R f) (g : U ⟶ T),
    A.map g (app f hf) = app (g ≫ f) (R.downward_closed hf g)

class Separated (A : Atlas) : Prop where
  unique : ∀ {S : Site} {R : Sieve S}, R ∈ etaleTopology S → ∀ {x y : A.Obj S} (a b : x ⟶ y),
    (∀ {T : Site} (f : T ⟶ S), R f → A.map f a = A.map f b) → a = b

class Prestack (A : Atlas) : Prop extends Separated A where
  glue : ∀ {S : Site} {R : Sieve S}, R ∈ etaleTopology S → ∀ {x y : A.Obj S}
    (p : A.Compatible R x y), ∃ a : x ⟶ y, ∀ {T : Site} (f : T ⟶ S) (hf : R f), A.map f a = p.app f hf

@[simp] theorem map_inv (f : T ⟶ S) {x y : A.Obj S} (a : x ⟶ y) :
    A.map f (inv a) = inv (A.map f a) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← A.map_comp,IsIso.hom_inv_id,A.map_id]

attribute [simp] map_id map_comp unit chain
end Atlas


end LeanK6.Divisibility.RootComparison.Etale
end
