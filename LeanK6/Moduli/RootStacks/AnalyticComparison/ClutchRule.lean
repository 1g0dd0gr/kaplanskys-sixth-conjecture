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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchNormalization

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

structure Rule (A B : Atlas) (m r : ℕ) [Fact (2 ≤ m)] where
  obj : ∀ {S : Site}, A.Obj S → B.Obj S → Framed m r S
  map : ∀ {S : Site} {x x' : A.Obj S} {y y' : B.Obj S}, (x ⟶ x') → (y ⟶ y') → (obj x y ⟶ obj x' y')
  map_id : ∀ {S : Site} (x : A.Obj S) (y : B.Obj S), map (𝟙 x) (𝟙 y) = 𝟙 (obj x y)
  map_comp : ∀ {S : Site} {x x' x'' : A.Obj S} {y y' y'' : B.Obj S}
    (p : x ⟶ x') (q : y ⟶ y') (p' : x' ⟶ x'') (q' : y' ⟶ y''),
    map (p ≫ p') (q ≫ q') = map p q ≫ map p' q'
  pull : ∀ {S T : Site} (f : T ⟶ S) (x : A.Obj S) (y : B.Obj S),
    (obj x y).pull f = obj (x.pull f) (y.pull f)
  natural : ∀ {S T : Site} (f : T ⟶ S) {x x' : A.Obj S} {y y' : B.Obj S}
    (p : x ⟶ x') (q : y ⟶ y'),
    res f (map p q) ≫ eqToHom (pull f x' y') =
      eqToHom (pull f x y) ≫ map (A.map f p) (B.map f q)

namespace Rule
variable {A B : Atlas} (F : Rule A B m r)

def via {x : A.Obj S} {y : B.Obj S} {u : A.Obj T} {v : B.Obj T}
    (f : T ⟶ S) (a : x.pull f ⟶ u) (b : y.pull f ⟶ v) :
    (F.obj x y).pull f ⟶ F.obj u v :=
  eqToHom (F.pull f x y) ≫ F.map a b

omit [NeZero r] in
theorem via_id (x : A.Obj S) (y : B.Obj S) :
    F.via (x:=x) (y:=y) (𝟙 S) (𝟙 x) (𝟙 y) = 𝟙 (F.obj x y) := by
  exact (Category.id_comp _).trans (F.map_id x y)

omit [NeZero r] in
theorem eq_push {x y : Framed m r S} (f : T ⟶ S) (h : x = y) :
    res f (eqToHom h) = eqToHom (congrArg (fun u => Framed.pull u f) h) := by
  subst y
  exact res_id f x

omit [NeZero r] in
theorem via_comp {x : A.Obj S} {y : B.Obj S} {u : A.Obj T} {v : B.Obj T}
    {i : A.Obj U} {j : B.Obj U} (f : T ⟶ S) (g : U ⟶ T)
    (a : x.pull f ⟶ u) (b : y.pull f ⟶ v) (c : u.pull g ⟶ i) (d : v.pull g ⟶ j) :
    res g (F.via (x:=x) (y:=y) f a b) ≫ F.via (x:=u) (y:=v) g c d =
      F.via (x:=x) (y:=y) (g ≫ f) (A.map g a ≫ c) (B.map g b ≫ d) := by
  rw [via,via,via,res_comp,eq_push,Category.assoc,← Category.assoc (res g _),F.natural,
    ← Category.assoc,← Category.assoc,eqToHom_trans,F.map_comp,Category.assoc]

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
