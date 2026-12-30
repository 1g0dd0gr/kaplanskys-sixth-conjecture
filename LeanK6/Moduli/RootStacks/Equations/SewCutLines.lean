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

public import LeanK6.Moduli.RootStacks.Equations.SewInactive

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
local notation "ht" => (Fact.out : 2 ≤ t)

def left_correction (h : Grafted J C D G) (P : Cut t) : GluingFactor C D :=
  if b : P.val ∈ C.vertices then
    GluingFactor.left (outer_low h (P.strand b)) /
      GluingFactor.left (outer_high h (P.strand b))
  else 1

theorem left_section {P : Cut t} {Q : Cut n} (f : Q.val = outerSet J P.val)
   (h : Grafted J C D G) [NeZero r] {x : Stable t r} {y : Stable s r}
    (hx : x ∈ C.vicinity) (hy : y ∈ D.vicinity) :
    localRoot G (J.graft x y) (.inr Q) =
      (left_correction h P).lift x y * localRoot C x (.inr P) := by
  unfold left_correction
  split
  next b =>
    exact node_section (outer_low h (P.strand b)) (outer_high h (P.strand b))
      (outer_aligned J x y) hx (graft_mem h hx hy) rfl f
  next b =>
    rw [section_off _ b,section_off _ (outer_inactive h f b),mul_one]
    rfl

def left_cut_line [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    {P : Cut t} {Q : Cut n} (f : Q.val = outerSet J P.val) : Line J (.inr Q) where
  role := .left (.inr P)
  mark _ _ _ _ _ e := nomatch e
  corr h := left_correction h P
  sections h := by intros; exact left_section f h ‹_› ‹_›
  motion := by
    intro C C' D D' G G' h h' r _ x x' y y' g u hx hy hx' hy' e v
    have rest := motion_nonzero h h' hx hy hx' hy' e v (Role.left (.inr P))
      (left_section f h hx hy) (left_section f h' hx' hy')
    by_cases l : P.val ∈ C.vertices
    · by_cases k : P.val ∈ C'.vertices
      · rw [left_correction,left_correction,dite_eq_left l,dite_eq_left k]
        exact node_motion (outer_low h (P.strand l)) (outer_high h (P.strand l))
          (outer_low h' (P.strand k)) (outer_high h' (P.strand k))
          (outer_aligned J x y) hx hx' (graft_mem h hx hy)
          (graft_mem h' (RootCurve.belongs hx' e) (RootCurve.belongs hy' v))
          (outer_balanced J g u) e rfl rfl f f
      exact rest (.inr ((section_off x' k).trans_ne one_ne_zero))
    exact rest (.inl ((section_off x l).trans_ne one_ne_zero))


def right_correction [Fact (2 ≤ t)] (h : Grafted J C D G) (P : Cut s) : GluingFactor C D :=
  if b : P.val ∈ D.vertices then
    GluingFactor.right (inner_low h ht (P.strand b)) /
      GluingFactor.right (inner_high h ht (P.strand b))
  else 1

theorem right_section [Fact (2 ≤ t)] {P : Cut s} {Q : Cut n} (f : Q.val = innerSet J P.val)
   (h : Grafted J C D G) [NeZero r] {x : Stable t r} {y : Stable s r}
    (hx : x ∈ C.vicinity) (hy : y ∈ D.vicinity) :
    localRoot G (J.graft x y) (.inr Q) =
      (right_correction h P).lift x y * localRoot D y (.inr P) := by
  unfold right_correction
  split
  next b =>
    exact node_section (inner_low h ht (P.strand b)) (inner_high h ht (P.strand b))
      (inner_aligned J x y) hy (graft_mem h hx hy) rfl f
  next b =>
    rw [section_off _ b,section_off _ (inner_inactive h f b),mul_one]
    rfl

def right_cut_line [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    {P : Cut s} {Q : Cut n} (f : Q.val = innerSet J P.val) : Line J (.inr Q) where
  role := .right (.inr P)
  mark _ _ _ _ _ e := nomatch e
  corr h := right_correction h P
  sections h := by intros; exact right_section f h ‹_› ‹_›
  motion := by
    intro C C' D D' G G' h h' r _ x x' y y' g u hx hy hx' hy' e v
    have rest := motion_nonzero h h' hx hy hx' hy' e v (Role.right (.inr P))
      (right_section f h hx hy) (right_section f h' hx' hy')
    by_cases l : P.val ∈ D.vertices
    · by_cases k : P.val ∈ D'.vertices
      · rw [right_correction,right_correction,dite_eq_left l,dite_eq_left k]
        exact node_motion (inner_low h ht (P.strand l)) (inner_high h ht (P.strand l))
          (inner_low h' ht (P.strand k)) (inner_high h' ht (P.strand k))
          (inner_aligned J x y) hy hy' (graft_mem h hx hy)
          (graft_mem h' (RootCurve.belongs hx' e) (RootCurve.belongs hy' v))
          (inner_balanced J g u) v rfl rfl f f
      exact rest (.inr ((section_off y' k).trans_ne one_ne_zero))
    exact rest (.inl ((section_off y l).trans_ne one_ne_zero))

end Sew

end LeanK6.Divisibility.RootAlgebra
end
