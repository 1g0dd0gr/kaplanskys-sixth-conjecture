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

public import LeanK6.Moduli.RootStacks.Equations.SewMark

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

open Pivot Orbifold

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


def top_line (J : Join t s n a) : Line J (.inl none) where
  role := .left (.inl none)
  mark _ _ e _ _ _ := e _
  corr h := .left (top_pivot h ht hn)
  sections := by intros; exact (mul_zero _).symm
  motion := by
    intro C C' D D' G G' h h' r _ x x' y y' g u hx hy hx' hy' e _
    have l := (top_pivot h ht hn).motion (top_pivot h' ht hn) (outer_aligned J x y) hx hx'
      (marking_same ht hx hx' e none).le (outer_balanced J g u) e
    rw [show (1 : Phase r).val.val = (1 : ℂ) from rfl,one_mul] at l
    exact l

def left_line (J : Join t s n a) (i : Fin n) (hi : i ∉ run n a s) : Line J (.inl (some i)) where
  role := .left (.inl (some (J.out i)))
  mark _ _ e _ _ _ := e _
  corr h := (GluingFactor.left (outer_mark h ht hn i hi))⁻¹
  sections := by intros; exact (mul_zero _).symm
  motion := by
    intro C C' D D' G G' h h' r _ x x' y y' g u hx hy hx' hy' e d
    refine finite_motion (outer_mark h ht hn i hi) (outer_mark h' ht hn i hi) (outer_aligned J x y)
      hx hx' (graft_mem h hx hy) (graft_mem h' (RootCurve.belongs hx' e) (RootCurve.belongs hy' d))
      (outer_balanced J g u) e ?_
    change graftPhase J g u i i * 1 = _
    rw [graftPhase,ite_eq_right (fun t => hi t.1),mul_one]

def right_line (J : Join t s n a) (i : Fin n) (hi : i ∈ run n a s) : Line J (.inl (some i)) where
  role := .right (.inl (some (J.into i)))
  mark _ _ _ e _ _ := e _
  corr h := (GluingFactor.right (inner_mark h hs hn i hi))⁻¹
  sections := by intros; exact (mul_zero _).symm
  motion := by
    intro C C' D D' G G' h h' r _ x x' y y' g u hx hy hx' hy' e d
    refine finite_motion (inner_mark h hs hn i hi) (inner_mark h' hs hn i hi) (inner_aligned J x y)
      hy hy' (graft_mem h hx hy) (graft_mem h' (RootCurve.belongs hx' e) (RootCurve.belongs hy' d))
      (inner_balanced J g u) d ?_
    change graftPhase J g u i i * _ = _
    rw [graftPhase,ite_eq_left ⟨hi,hi⟩,ite_eq_left rfl,mul_comm,inv_mul_cancel_left]

def mark_line (J : Join t s n a) : ∀ i, Line J (.inl i)
  | none => top_line J
  | some i => if b : i ∈ run n a s then right_line J i b else left_line J i b

end Sew

end LeanK6.Divisibility.RootAlgebra
end
