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

public import LeanK6.Moduli.RootStacks.Equations.SewFactors
public import LeanK6.Moduli.RootStacks.Equations.SewGlue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted
variable {G' : Tree n} {T T' : Tree m}


namespace Band
variable (J : Join t s n a)


def left : Index t := .inl (some ⟨a,J.mark⟩)
def right (s : ℕ) : Index s := .inl none

theorem not_inside {S : Cluster t} (hs : 2 ≤ S.card) : ¬outerSet J S ⊆ seam J := by
  intro sub
  have only (i : Fin t) (hi : i ∈ S) : i = ⟨a,J.mark⟩ := by
    obtain ⟨k,rfl⟩ := out_onto J i
    exact (out_eq J k).mpr ((mem_seam J).mp (sub (mem_outerSet.mpr hi)))
  obtain ⟨i,hi,j,hj,e⟩ := one_lt_card.mp hs
  exact e ((only i hi).trans (only j hj).symm)

theorem outer_distinct (P : Cut t) (S : Cluster s) :
    outerSet J P.val ≠ innerSet J S := by
  intro e
  apply not_inside J P.property.2
  rw [e]
  exact inner_order.mpr (subset_univ _)

theorem outer_injective : Function.Injective (outerSet J) := by
  intro S T e
  exact Subset.antisymm (outer_order.mp e.le) (outer_order.mp e.ge)

theorem inner_injective : Function.Injective (innerSet J) := by
  intro S T e
  exact Subset.antisymm (inner_order.mp e.le) (inner_order.mp e.ge)

def leftCut (P : Cut t) : Cut n := ⟨outerSet J P.val,by
  intro h
  apply P.property.1
  apply outer_injective J
  rw [h]
  exact (show outerSet J univ = univ by ext; simp).symm, by
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp P.property.2
  exact one_lt_card.mpr ⟨outMap J i,by simpa using hi,
    outMap J j,by simpa using hj,(outMap J).injective.ne d⟩⟩

theorem inner_size {S : Cluster s} (h : 2 ≤ S.card) : 2 ≤ (innerSet J S).card := by
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp h
  exact one_lt_card.mpr ⟨inMap J i,mem_innerSet.mpr ⟨inMap_mem J _,by simpa using hi⟩,
    inMap J j,mem_innerSet.mpr ⟨inMap_mem J _,by simpa using hj⟩,(inMap J).injective.ne d⟩

variable [Fact (2 ≤ t)]

theorem inner_proper (S : Cluster s) : innerSet J S ≠ univ := by
  intro e
  apply not_inside J (S:=univ) (by simpa using (Fact.out : 2 ≤ t))
  have h : innerSet J S ⊆ seam J := inner_order.mpr (subset_univ _)
  rw [e] at h
  exact (subset_univ _).trans h

def rightCut (P : Cut s) : Cut n :=
  ⟨innerSet J P.val,inner_proper J _,inner_size J P.property.2⟩

variable [Fact (2 ≤ s)]

def seamCut : Cut n :=
  ⟨seam J,inner_proper J _,inner_size J (by simpa using (Fact.out : 2 ≤ s))⟩

def node : Index n := .inr (seamCut J)

theorem seam_vertices (g : Grafted J C D G) : (seamCut J).val ∈ G.vertices :=
  (g.inside (D.top Fact.out)).property

def leftSlot : Index t → Index n
  | .inl none => .inl none
  | .inl (some i) => if i = ⟨a,J.mark⟩ then node J else .inl (some (outMap J i))
  | .inr P => .inr (leftCut J P)

def rightSlot : Index s → Index n
  | .inl none => node J
  | .inl (some i) => .inl (some (inMap J i))
  | .inr P => .inr (rightCut J P)

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
