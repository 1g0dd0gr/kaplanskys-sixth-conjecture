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

public import LeanK6.Moduli.MarkedSpheres.Ratios
public import LeanK6.Moduli.MarkedSpheres.Dimension

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Distance
variable {q : Curves m} {A B D : Distance m} {C : Tree m} {S T : Cluster m}

theorem Same.symm (h : Same A B q) : Same B A q := Eq.symm h

theorem Same.le (h : Same A B q) : Inside A B q := Eq.subset h

theorem Same.trans (h : Same A B q) (g : Same B D q) : Same A D q := Eq.trans h g

theorem Inside.trans (h : Inside A B q) (g : Inside B D q) : Inside A D q := Subset.trans h g

theorem same_of_forks (h : q ∈ C.locus) (f : C.Fork S A.a A.b) (g : C.Fork S B.a B.b) :
    A.Same B q := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [Tree.mem_locus] at h
  rw [Same,locus,locus,coords_forget]
  exact Tree.domain_same h (V:=⟨S,f.vertex⟩) f g

theorem inside_of_forks (h : q ∈ C.locus) (f : C.Fork S A.a A.b) (g : C.Fork T B.a B.b)
    (le : S ⊆ T) : A.Inside B q := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  have up : T ⊆ B.locus (forget x) := g.join_eq ▸ h B.a B.b g.ne
  exact (A.fork x).le (B.fork x).vertex (up (le f.left)) (up (le f.right))

variable [NeZero r] {x : Stable m r}

theorem Inside.finite (h : Inside A B (forget x)) :
    x.val B.a A.a B.b ≠ OnePoint.infty ∧ x.val B.a A.b B.b ≠ OnePoint.infty :=
  ⟨finite_at (reconstruct_coord x).symm (B.fork x) (h (A.fork x).left),
   finite_at (reconstruct_coord x).symm (B.fork x) (h (A.fork x).right)⟩

theorem Inside.quotient_of_eq (h : Inside A B (forget x)) (e : A.a = B.a) :
    A.quotientRoot B x = Tree.orientationRoot r A.a A.b / Tree.orientationRoot r B.a B.b *
      value (x.val B.a A.b B.b) := by
  rw [quotientRoot]
  congr 1
  unfold rootRate
  rw [e]
  exact (ratio_limit h.finite.2).limUnder_eq

end Distance

namespace Tree.Axis
variable {C : Tree m} {V : C.Node} (A : Axis V)
variable {q : Curves m}

def low : Distance m := ⟨A.i,A.j,A.below.ne⟩
def high : Distance m := ⟨A.i,A.k,A.above.ne⟩

theorem nested (h : q ∈ C.locus) : A.low.Inside A.high q :=
  Distance.inside_of_forks h A.below A.above (C.parent_above V).1

variable [NeZero r] {x : Stable m r}

theorem formula (h : x ∈ C.vicinity) : A.parameter x = A.low.quotientRoot A.high x :=
  ((A.nested (mem_locus.mpr h)).quotient_of_eq rfl).symm

theorem normal_eq (h : q ∈ C.locus) : A.normal q = A.low.quotientValue A.high q := by
  obtain ⟨y,rfl⟩ := forget_surjective 1 q
  rw [← (A.nested h).power,← A.formula (mem_locus.mp h),A.power (mem_locus.mp h)]

end Tree.Axis

end LeanK6.Divisibility.Moduli
end
