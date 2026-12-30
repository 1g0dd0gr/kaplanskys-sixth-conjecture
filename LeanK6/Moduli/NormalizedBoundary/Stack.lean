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

public import LeanK6.Moduli.NormalizedBoundary.Full

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 29000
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

open Pseudofunctor
variable {P : Sieve S}

theorem lift_square {X Y Z W : Object m r S}
    {u : X ⟶ Y} {v : Z ⟶ W} {a : X ⟶ Z} {b : Y ⟶ W}
    {b' : Y.obj ⟶ W.obj}
    (q : b.map = b') (k : u.map ≫ b' = a.map ≫ v.map) : u ≫ b = a ≫ v := by
  subst b'
  exact Object.Hom.ext k

namespace Descent

def isoOfPull {ι : Type*} {A : ι → Site} {f : ∀ i, A i ⟶ S} (D E : Descent m r f)
    (p : ∀ i, part D i ≅ part E i)
    (k : ∀ {T : Site} (q : T ⟶ S) {i j : ι} (a : T ⟶ A i) (b : T ⟶ A j)
      (e : a ≫ f i = q) (h : b ≫ f j = q),
      (Object.pull m r a).map (p i).hom ≫ transition E q a b e h =
        transition D q a b e h ≫ (Object.pull m r b).map (p j).hom) : D ≅ E :=
  DescentData.isoMk p (@fun _ q _ _ a b e h => k q a b e h)

variable (D : Descent m r (Atlas.members P))

def localComponents (f : T ⟶ S) (h : P f) : Components (Cut m) T.unop :=
  (part D (P.arrows.categoryMk f h)).components

theorem compatible (f : T ⟶ S) (h : P f) (g : U ⟶ T) :
    (localComponents D f h).pull g = localComponents D (g ≫ f) (P.downward_closed h g) :=
  (transition D (g ≫ f) (i:=P.arrows.categoryMk f h)
    (j:=P.arrows.categoryMk (g ≫ f) (P.downward_closed h g)) g (𝟙 U) rfl rfl).agree

variable (hp : P ∈ etaleTopology S)

def ambientGlue : Ambient m r S :=
  Atlas.Descent.glued (underlying D) (Atlas.Descent.covers hp _)

def localArrow (i : P.arrows.category) :
    (part D i).obj ⟶ (ambientGlue D hp).restrict i.obj.hom :=
  Atlas.Descent.link (underlying D) (Atlas.Descent.covers hp _) i

def localPoint (f : T ⟶ S) (h : P f) : Fiber ((ambientGlue D hp).restrict f) :=
  let i := P.arrows.categoryMk f h
  Fiber.change (localArrow D hp i) (part D i).point

theorem localPoint_compatible (f : T ⟶ S) (h : P f) (g : U ⟶ T) :
    (localPoint D hp f h).pull g = localPoint D hp (g ≫ f) (P.downward_closed h g) := by
  let i := P.arrows.categoryMk f h
  exact (Fiber.change_pull (localArrow D hp i) (part D i).point g).trans
    (Subtype.ext (compatible D f h g))

theorem exists_point :
    ∃ e : Fiber (ambientGlue D hp), ∀ i : P.arrows.category,
      (part D i).components = e.val.pull i.obj.hom := by
  obtain ⟨d,hd,_⟩ := Fiber.glue hp (localPoint D hp) (localPoint_compatible D hp)
  exact ⟨d,fun i => (congrArg Subtype.val (hd i.obj.hom i.property)).symm⟩

def glued : Object m r S :=
  ⟨ambientGlue D hp,(exists_point D hp).choose.val,(exists_point D hp).choose.property⟩

def link (i : P.arrows.category) :
    part D i ⟶ (glued D hp).restrict i.obj.hom :=
  ⟨localArrow D hp i,(exists_point D hp).choose_spec i⟩

def isoAt (i : P.arrows.category) :
    part D i ≅ (glued D hp).restrict i.obj.hom := asIso (link D hp i)

theorem link_compatible (q : T ⟶ S) {i j : P.arrows.category}
    (a : T ⟶ i.obj.left) (b : T ⟶ j.obj.left) (e : a ≫ i.obj.hom = q) (h : b ≫ j.obj.hom = q) :
    (Object.pull m r a).map (link D hp i) ≫
        transition (canonical (Atlas.members P) (glued D hp)) q (i:=i) (j:=j) a b e h =
      transition D q (i:=i) (j:=j) a b e h ≫ (Object.pull m r b).map (link D hp j) :=
  lift_square (canonical_restrict (glued D hp) q (f:=Atlas.members P) (i:=i) (j:=j) a b e h)
    (Atlas.Descent.link_compatible (underlying D) (Atlas.Descent.covers hp _) q
      (i:=i) (j:=j) a b e h)

def iso : D ≅ canonical (Atlas.members P) (glued D hp) :=
  isoOfPull _ _ (isoAt D hp)
    (@fun _ q i j a b e h => link_compatible D hp q (i:=i) (j:=j) a b e h)

end Descent

theorem descent_equivalence (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (hp : P ∈ etaleTopology S) :
    ((diagram m r).toDescentData (Atlas.members P)).IsEquivalence where
  full := (fullyFaithful m r hp).full
  faithful := (fullyFaithful m r hp).faithful
  essSurj := ⟨fun D => ⟨Descent.glued D hp,⟨(Descent.iso D hp).symm⟩⟩⟩

theorem isStack (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (diagram m r).IsStack etaleTopology := by
  apply IsStack.of_isStackFor
  intro S P hp
  exact ⟨descent_equivalence m r hp⟩

def stack (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : StackOnSite.{1,1} etaleTopology where
  F := diagram m r
  fibers := groupoids m r
  descent := isStack m r

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
