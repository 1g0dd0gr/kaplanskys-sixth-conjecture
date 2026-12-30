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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocRead
public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocProduct

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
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

variable [hn : Fact (2 ≤ n)] {X : ∀ i, On (d i) r S} {Y : ∀ i, On (d i) r T}

def valuesDown (f : T ⟶ S) (u : ∀ i, (X i).restrict f ⟶ Y i) (g : U ⟶ T)
    (h : meet X (g ≫ f)) (k : meet Y g) (i : ι) :
    values X (g ≫ f) h i ⟶ values Y g k i :=
  frameHom _ _ ((u i).app g (h i) (k i))

theorem readMap (P : Plan d n) (f : T ⟶ S) (u : ∀ i, (X i).restrict f ⟶ Y i)
    (g : U ⟶ T) (h : meet X (g ≫ f)) (k : meet Y g)
    (b : (P.stack X).domain (g ≫ f)) (c : (P.stack Y).domain g) :
    frameHom _ _ ((P.descend f u).app g b c) ≫ P.interpret Y g k c =
      P.interpret X (g ≫ f) h b ≫ P.tileMap (valuesDown f u g h k) := by
  revert hn
  induction P with
  | leaf i =>
    intro _ _ _
    exact (Category.comp_id (valuesDown f u g h k i)).trans (Category.id_comp _).symm
  | @fork t s n a ht hs hn J p q hp hq =>
    intro _ b c
    let v := (rule J r).selected (p.stack X) (q.stack X) (g ≫ f) b
    let w := (rule J r).selected (p.stack Y) (q.stack Y) g c
    let p₁ := (rule J r).left (p.stack X) (q.stack X) (g ≫ f) b
    let q₁ := (rule J r).right (p.stack X) (q.stack X) (g ≫ f) b
    let p₂ := (rule J r).left (p.stack Y) (q.stack Y) g c
    let q₂ := (rule J r).right (p.stack Y) (q.stack Y) g c
    exact normalize_product J v w ((p.descend f u).app g p₁ p₂)
      ((q.descend f u).app g q₁ q₂) (p.interpret X _ h p₁) (q.interpret X _ h q₁)
      (p.interpret Y _ k p₂) (q.interpret Y _ k q₂) (p.tileMap (valuesDown f u g h k))
      (q.tileMap (valuesDown f u g h k)) (hp p₁ p₂) (hq q₁ q₂)

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
