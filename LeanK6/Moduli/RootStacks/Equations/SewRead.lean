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

public import LeanK6.Moduli.RootStacks.Equations.SewGeneric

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

theorem exists_whole (J : Join t s n a) (C : Tree t) (D : Tree s) : ∃ G, Grafted J C D G := by
  let p := clutch J C.classOf D.classOf
  obtain ⟨G,e⟩ : ∃ G : Tree n, G.classOf = p := Quotient.exists_rep p
  exact ⟨G,(congrArg Curves.coords e).trans (clutch_coords _ _ _)⟩

def whole (J : Join t s n a) (C : Tree t) (D : Tree s) : Tree n := (exists_whole J C D).choose

theorem grafted (J : Join t s n a) (C : Tree t) (D : Tree s) : Grafted J C D (whole J C D) :=
  (exists_whole J C D).choose_spec

variable {i j k : Fin n} (h : Grafted J C D G)

include h

theorem to_inner (ne : i ≠ j) (b : i ∈ run n a s ∧ j ∈ run n a s) (e : k ∈ G.join i j) :
    k ∈ run n a s ∧ J.into k ∈ D.join (J.into i) (J.into j) :=
  mem_innerSet.mp (h.inner_join ne b.1 b.2 ▸ e)

theorem to_outer (ne : i ≠ j) (b : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) (e : k ∈ G.join i j) :
    J.out k ∈ C.join (J.out i) (J.out j) :=
  mem_outerSet.mp (h.outer_join ne b ▸ e)

theorem clutch_locus {x : Curves t} {y : Curves s} (a₁ : x ∈ C.locus) (a₂ : y ∈ D.locus) :
    clutch J x y ∈ G.locus := by
  intro i j ne k e
  rw [clutch_coords,mem_support,Join.ratio]
  by_cases b : i ∈ run n a s ∧ j ∈ run n a s
  · obtain ⟨hk,t⟩ := to_inner h ne b e
    rw [ite_eq_left b,ite_eq_left hk]
    exact mem_support.mp (a₂ _ _ (J.into_ne ne b.1 b.2) t)
  rw [ite_eq_right b]
  exact mem_support.mp (a₁ _ _ (J.out_ne ne b) (to_outer h ne b e))

def read (x : Coarse C R) (y : Coarse D R) (ne : i ≠ j) (e : k ∈ G.join i j) : R :=
  if b : i ∈ run n a s ∧ j ∈ run n a s then
    (Formula.read (t:=1) _ _ _ (fun z _ =>
      z.curve_mem _ _ (J.into_ne ne b.1 b.2) (to_inner h ne b e).2)).val y isUnit_one
  else
    (Formula.read (t:=1) _ _ _ (fun z _ =>
      z.curve_mem _ _ (J.out_ne ne b) (to_outer h ne b e))).val x isUnit_one

theorem read_map (f : R →+* S) (x : Coarse C R) (y : Coarse D R)
    (ne : i ≠ j) (e : k ∈ G.join i j) :
    f (read h x y ne e) = read h (x.push f) (y.push f) ne e := by
  unfold read
  split <;> exact Formula.map _ f _ _

theorem read_complex (x : Coarse C ℂ) (y : Coarse D ℂ) (ne : i ≠ j) (e : k ∈ G.join i j) :
    read h x y ne e = value ((clutch J x.curve y.curve).coords i k j) := by
  rw [read,clutch_coords,Join.ratio]
  split
  next b =>
    rw [ite_eq_left (to_inner h ne b e).1]
    exact Formula.read_complex _ _ _ _ _ _
  next => exact Formula.read_complex _ _ _ _ _ _

end Sew

end LeanK6.Divisibility.RootAlgebra
end
