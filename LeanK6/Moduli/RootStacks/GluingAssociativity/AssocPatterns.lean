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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocPlan

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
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

namespace Plan

variable {ι : Type} {d : ι → ℕ} {P Q U : Plan d n}

theorem Same.refl (P : Plan d n) : Same P P :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Same.symm (e : Same P Q) : Same Q P :=
  ⟨fun x => (e.stable x).symm,fun x => (e.labelled x).symm,fun x => (e.array x).symm⟩

theorem Same.trans (e : Same P Q) (u : Same Q U) : Same P U :=
  ⟨fun x => (e.stable x).trans (u.stable x),fun x => (e.labelled x).trans (u.labelled x),
    fun x => (e.array x).trans (u.array x)⟩

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]

theorem Same.fork {J : Join t s n a} {A A' : Plan d t} {B B' : Plan d s}
    (p : Same A A') (q : Same B B') : Same (.fork J A B) (.fork J A' B') :=
  ⟨fun x => congrArg₂ J.graft (p.stable x) (q.stable x),
    fun x => congrArg₂ J.glue (p.labelled x) (q.labelled x),
    fun x => congrArg₂ (weave J) (p.array x) (q.array x)⟩

section Nested
variable {l u b : ℕ}
variable (J₁ : Join t s m a) (J₂ : Join m u n (a+b)) (J₃ : Join s u l b)
  (J₄ : Join t l n a)
variable [Fact (2 ≤ m)] [Fact (2 ≤ l)] [Fact (2 ≤ u)]

theorem nested (x : Plan d t) (y : Plan d s) (z : Plan d u) :
    Same (.fork J₄ x (.fork J₃ y z)) (.fork J₂ (.fork J₁ x y) z) where
  stable v := Join.graft_nested J₁ J₂ J₃ J₄ (x.stable v) (y.stable v) (z.stable v)
  labelled v := Join.glue_nested J₁ J₂ J₃ J₄ (x.labelled v) (y.labelled v) (z.labelled v)
  array v := weave_nested J₁ J₂ J₃ J₄ (x.array v) (y.array v) (z.array v)

end Nested

section Disjoint
variable {l u b c : ℕ}
variable (J₁ : Join t s m b) (J₂ : Join m u n a) (J₃ : Join t u l a)
  (J₄ : Join l s n c) (hab : a < b) (hc : c+1 = b+u)
variable [Fact (2 ≤ m)] [Fact (2 ≤ l)] [Fact (2 ≤ u)]

include hab hc in
theorem disjoint (x : Plan d t) (y : Plan d s) (z : Plan d u) :
    Same (.fork J₂ (.fork J₁ x y) z) (.fork J₄ (.fork J₃ x z) y) where
  stable v := Join.graft_disjoint J₁ J₂ J₃ J₄ hab hc (x.stable v) (y.stable v) (z.stable v)
  labelled v := Join.glue_disjoint J₁ J₂ J₃ J₄ hab hc (x.labelled v) (y.labelled v) (z.labelled v)
  array v := weave_disjoint J₁ J₂ J₃ J₄ hab hc (x.array v) (y.array v) (z.array v)

end Disjoint

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
