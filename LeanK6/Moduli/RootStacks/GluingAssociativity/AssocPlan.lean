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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocAdapted

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 43000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]

inductive Plan {ι : Type} (d : ι → ℕ) : ℕ → Type
  | leaf (i : ι) : Plan d (d i)
  | fork {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    (J : Join t s n a) (p : Plan d t) (q : Plan d s) : Plan d n

namespace Plan

variable {ι : Type} {d : ι → ℕ}
variable [∀ i, Fact (2 ≤ d i)]


def tree (T : ∀ i, Tree (d i)) : {n : ℕ} → Plan d n → Tree n
  | _, .leaf i => T i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => whole J (p.tree T) (q.tree T)

def coarse (x : ∀ i, Curves (d i)) : {n : ℕ} → Plan d n → Curves n
  | _, .leaf i => x i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => clutch J (p.coarse x) (q.coarse x)

def stable [NeZero r] (x : ∀ i, Stable (d i) r) : {n : ℕ} → Plan d n → Stable n r
  | _, .leaf i => x i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => J.graft (p.stable x) (q.stable x)

def labelled [NeZero r] (x : ∀ i, Labelled (d i) r) : {n : ℕ} → Plan d n → Labelled n r
  | _, .leaf i => x i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => J.glue (p.labelled x) (q.labelled x)

def array (x : ∀ i, ArrayAt (d i) M) : {n : ℕ} → Plan d n → ArrayAt n M
  | _, .leaf i => x i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => weave J (p.array x) (q.array x)

def slots {M : Type} [CommMonoid M] (f : ∀ i, Index (d i) → M) :
    {n : ℕ} → Plan d n → Index n → M
  | _, .leaf i => f i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => weaveSlots J (p.slots f) (q.slots f)

omit [∀ i, Fact (2 ≤ d i)] in
theorem tree_class (P : Plan d n) (T : ∀ i, Tree (d i)) :
    (P.tree T).classOf = P.coarse (fun i => (T i).classOf) := by
  induction P with
  | leaf => rfl
  | fork J p q hp hq => rw [tree,coarse,whole_class,hp,hq]

omit [∀ i, Fact (2 ≤ d i)] in
theorem forget_eq [NeZero r] (P : Plan d n) (x : ∀ i, Stable (d i) r) :
    forget (P.stable x) = P.coarse (fun i => forget (x i)) := by
  induction P with
  | leaf => rfl
  | fork J p q hp hq => rw [stable,coarse,graft_forget,hp,hq]

omit [∀ i, Fact (2 ≤ d i)] in
theorem proj_eq [NeZero r] (P : Plan d n) (x : ∀ i, Labelled (d i) r) :
    (P.labelled x).proj = P.stable (fun i => (x i).proj) := by
  induction P with
  | leaf => rfl
  | fork J p q hp hq => rw [labelled,stable,J.glue_proj,hp,hq]

omit [∀ i, Fact (2 ≤ d i)] in
theorem belongs [NeZero r] (P : Plan d n) {T : ∀ i, Tree (d i)}
    {x : ∀ i, Stable (d i) r} (e : ∀ i, x i ∈ (T i).vicinity) :
    P.stable x ∈ (P.tree T).vicinity := by
  induction P with
  | leaf i => exact e i
  | fork J p q hp hq => exact graft_mem (grafted J _ _) hp hq

structure Same (P Q : Plan d n) : Prop where
  stable : ∀ {r : ℕ} [NeZero r] (x : ∀ i, Stable (d i) r), P.stable x = Q.stable x
  labelled : ∀ {r : ℕ} [NeZero r] (x : ∀ i, Labelled (d i) r), P.labelled x = Q.labelled x
  array : ∀ {M : Type} [CommGroup M] (x : ∀ i, ArrayAt (d i) M), P.array x = Q.array x

omit [∀ i, Fact (2 ≤ d i)] in
theorem Same.coarse {P Q : Plan d n} (e : P.Same Q) (x : ∀ i, Curves (d i)) :
    P.coarse x = Q.coarse x := by
  choose y hy using fun i => forget_surjective 1 (x i)
  have h := congrArg forget (e.stable y)
  rwa [forget_eq,forget_eq,funext hy] at h

omit [∀ i, Fact (2 ≤ d i)] in
theorem Same.tree {P Q : Plan d n} (e : P.Same Q) (T : ∀ i, Tree (d i)) :
    (P.tree T).classOf = (Q.tree T).classOf := by rw [tree_class,tree_class,e.coarse]

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
