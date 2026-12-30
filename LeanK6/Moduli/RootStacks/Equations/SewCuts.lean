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

public import LeanK6.Moduli.RootStacks.Equations.SewCoarse
public import LeanK6.Moduli.MarkedSpheres.Seam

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

variable {Q : Cut n}

theorem outer_ne_inner (J : Join t s n a) (P : Cut t) (B : Cluster s) :
    outerSet J P.val ≠ innerSet J B := by
  intro h
  have only (i : Fin t) (hi : i ∈ P.val) : i = ⟨a,J.mark⟩ := by
    obtain ⟨k,rfl⟩ := out_onto J i
    have w : k ∈ outerSet J P.val := mem_outerSet.mpr hi
    rw [h] at w
    exact (out_eq J k).mpr (mem_innerSet.mp w).1
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp P.property.2
  exact ne ((only i hi).trans (only j hj).symm)

theorem outer_eq {V W : Cluster t} (e : outerSet J V = outerSet J W) : V = W :=
  Subset.antisymm (outer_order.mp e.subset) (outer_order.mp e.symm.subset)

theorem inner_eq {V W : Cluster s} (e : innerSet J V = innerSet J W) : V = W :=
  Subset.antisymm (inner_order.mp e.subset) (inner_order.mp e.symm.subset)

variable (h : Grafted J C D G)
include h

theorem outer_inactive {P : Cut t} (e : Q.val = outerSet J P.val) (w : P.val ∉ C.vertices) :
    Q.val ∉ G.vertices := by
  intro u
  rcases h.all_vertices ⟨_,u⟩ with ⟨V,d⟩|⟨V,d⟩
  · have eq : P.val = V.val := outer_eq (e.symm.trans (congrArg Subtype.val d))
    exact w (eq.symm ▸ V.property)
  exact outer_ne_inner J P V.val (e.symm.trans (congrArg Subtype.val d))

theorem inner_inactive {P : Cut s} (e : Q.val = innerSet J P.val) (w : P.val ∉ D.vertices) :
    Q.val ∉ G.vertices := by
  intro u
  rcases h.all_vertices ⟨_,u⟩ with ⟨V,d⟩|⟨V,d⟩
  · exact outer_not_inner J V P.val ((congrArg Subtype.val d.symm).trans e).subset
  have eq : P.val = V.val := inner_eq (e.symm.trans (congrArg Subtype.val d))
  exact w (eq.symm ▸ V.property)

theorem no_cut (e : Q.val ≠ seam J)
    (f : ¬ ∃ P : Cut t, Q.val = outerSet J P.val)
    (g : ¬ ∃ P : Cut s, Q.val = innerSet J P.val) : Q.val ∉ G.vertices := by
  intro u
  rcases h.all_vertices ⟨_,u⟩ with ⟨V,d⟩|⟨V,d⟩
  · have lt : V.val ≠ univ := by
      intro b
      have w : Q.val = outerSet J V.val := congrArg Subtype.val d
      rw [b] at w
      exact Q.property.1 (w.trans (by ext i; simp))
    exact f ⟨cut (C:=C) ⟨V,lt⟩,congrArg Subtype.val d⟩
  have w : Q.val = innerSet J V.val := congrArg Subtype.val d
  have lt : V.val ≠ univ := fun b => e (w.trans (congrArg (innerSet J) b))
  exact g ⟨cut (C:=D) ⟨V,lt⟩,w⟩

end Sew

end LeanK6.Divisibility.RootAlgebra
end
