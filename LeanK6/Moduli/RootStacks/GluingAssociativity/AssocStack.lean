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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocFamilies

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

variable {X X' : ∀ i, On (d i) r S} {Y : ∀ i, On (d i) r T} {Z : ∀ i, On (d i) r U}

def stack (X : ∀ i, On (d i) r S) :
    {n : ℕ} → (P : Plan d n) → [Fact (2 ≤ n)] → On n r S
  | _, .leaf i, _ => X i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q, _ => (project J r S).obj (p.stack X,q.stack X)

def descend (f : T ⟶ S) (u : ∀ i, (X i).restrict f ⟶ Y i) :
    {n : ℕ} → (P : Plan d n) → [Fact (2 ≤ n)] → (P.stack X).restrict f ⟶ P.stack Y
  | _, .leaf i, _ => u i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q, _ => (project J r T).map (p.descend f u ×ₘ q.descend f u)

variable [hn : Fact (2 ≤ n)]

theorem descend_id (P : Plan d n) (X : ∀ i, On (d i) r S) :
    P.descend (𝟙 S) (Y:=X) (X:=X) (fun i => 𝟙 (X i)) = 𝟙 (P.stack X) := by
  revert hn
  induction P with
  | leaf i => intro; rfl
  | fork J p q hp hq =>
    intro
    rw [descend,hp,hq]
    exact (project J r S).map_id _

theorem descend_join (P : Plan d n) (f : T ⟶ S) (g : U ⟶ T)
    (u : ∀ i, (X i).restrict f ⟶ Y i) (v : ∀ i, (Y i).restrict g ⟶ Z i) :
    P.descend (X:=X) (g ≫ f) (fun i => (u i).restrict g ≫ v i) =
      (P.descend f u).restrict g ≫ P.descend g v := by
  revert hn
  induction P with
  | leaf i => intro; rfl
  | fork J p q hp hq =>
    intro
    rw [descend,hp,hq]
    exact (project J r U).map_comp
      ((p.descend f u).restrict g ×ₘ (q.descend f u).restrict g) (p.descend g v ×ₘ q.descend g v)

def operation (P : Plan d n) (r : ℕ) [NeZero r] (S : Site) :
    (∀ i, On (d i) r S) ⥤ On n r S where
  obj X := P.stack X
  map {X Y} u := P.descend (X:=X) (Y:=Y) (𝟙 S) u
  map_id X := P.descend_id X
  map_comp {X Y Z} u v :=
    P.descend_join (X:=X) (Y:=Y) (Z:=Z) (𝟙 S) (𝟙 S) u v

def projection (P : Plan d n) (X : ∀ i, On (d i) r S) (f : T ⟶ S) :
    (P.stack X).restrict f ⟶ P.stack (fun i => (X i).restrict f) :=
  P.descend (X:=X) f fun i => 𝟙 ((X i).restrict f)

theorem projection_join (P : Plan d n) (X : ∀ i, On (d i) r S) (f : T ⟶ S) (g : U ⟶ T) :
    P.projection X (g ≫ f) = (P.projection X f).restrict g ≫
      P.projection (fun i => (X i).restrict f) g := by
  unfold projection
  rw [← descend_join]
  exact congrArg (fun u => P.descend (X:=X) (Y:=fun i => (X i).restrict (g ≫ f)) (g ≫ f) u)
    (funext fun _ => (Category.id_comp _).symm)

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
