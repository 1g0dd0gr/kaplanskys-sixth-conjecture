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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocStack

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

def meet (X : ∀ i, On (d i) r S) : Sieve S where
  arrows := fun {_} f => ∀ i, (X i).domain f
  downward_closed := fun {_ _ _} h g i => (X i).domain.downward_closed (h i) g

theorem covers [Finite ι] (X : ∀ i, On (d i) r S) : meet X ∈ etaleTopology S := by
  let _ := Fintype.ofFinite ι
  let sieve : Finset ι → Sieve S := fun s =>
    { arrows := fun {_} f => ∀ i ∈ s, (X i).domain f
      downward_closed := fun {_ _ _} h g i hi => (X i).domain.downward_closed (h i hi) g }
  have e (s : Finset ι) : sieve s ∈ etaleTopology S := by
    induction s using Finset.induction_on with
    | empty =>
      refine etaleTopology.superset_covering ?_ (etaleTopology.top_mem S)
      exact fun {_} _ _ i h => False.elim (Finset.notMem_empty i h)
    | @insert i s _ hs =>
      refine etaleTopology.superset_covering ?_ (etaleTopology.intersection_covering (X i).cover hs)
      rintro T f ⟨v,w⟩ j u
      rcases Finset.mem_insert.mp u with rfl|h
      · exact v
      · exact w j h
  refine etaleTopology.superset_covering ?_ (e Finset.univ)
  exact fun {_} _ h i => h i (Finset.mem_univ _)

variable [hn : Fact (2 ≤ n)] {X : ∀ i, On (d i) r S} {Y : ∀ i, On (d i) r T}


def values (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f) : ∀ i, Framed (d i) r T :=
  fun i => Clutching.frame ((X i).obj f (h i))

def inspect_product {j l b o : ℕ} [Fact (2 ≤ j)] [Fact (2 ≤ l)] [Fact (2 ≤ b)]
    (J : Join j l b o) (M : On j r S) (N : On l r S) (f : T ⟶ S)
    (c : (rule J r).domain M N f)
    (p : Framed j r T) (q : Framed l r T)
    (u : Clutching.frame (M.obj f ((rule J r).left M N f c)) ⟶ p)
    (v : Clutching.frame (N.obj f ((rule J r).right M N f c)) ⟶ q) :
    Clutching.frame (((rule J r).output M N).obj f c) ⟶ productFrame J p q :=
  by
  let m := M.obj f ((rule J r).left M N f c)
  let n := N.obj f ((rule J r).right M N f c)
  let z : Clutching.frame (((rule J r).output M N).obj f c) ⟶
      productFrame J (Clutching.frame m) (Clutching.frame n) :=
    ((rule J r).selected M N f c).iso
  exact z ≫ productMap J u v

def interpret (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f) :
    {n : ℕ} → (P : Plan d n) → [Fact (2 ≤ n)] → (b : (P.stack X).domain f) →
      Clutching.frame ((P.stack X).obj f b) ⟶ P.tile (values X f h)
  | _, .leaf i, _, _ => 𝟙 (values X f h i)
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q, _, b =>
    inspect_product J (p.stack X) (q.stack X) f b (p.tile (values X f h)) (q.tile (values X f h))
      (p.interpret X f h ((rule J r).left (p.stack X) (q.stack X) f b))
        (q.interpret X f h ((rule J r).right (p.stack X) (q.stack X) f b))

def reading (P : Plan d n) (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f)
    (b : (P.stack X).domain f) : Clutching.Normal (P.tile (values X f h)) :=
  ⟨(P.stack X).obj f b,P.interpret X f h b⟩

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
