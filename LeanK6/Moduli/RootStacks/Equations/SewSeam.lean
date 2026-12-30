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

public import LeanK6.Moduli.RootStacks.Equations.SewCutLines
public import LeanK6.Moduli.RootStacks.Equations.SewMarkLines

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

open Grafted Pivot Orbifold

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


omit [Fact (2 ≤ t)] [Fact (2 ≤ n)] in
theorem seam_zero {Q : Cut n} (e : Q.val = seam J) (h : Grafted J C D G) [NeZero r]
    {x : Stable t r} {y : Stable s r} (hx : x ∈ C.vicinity) (hy : y ∈ D.vicinity) :
    localRoot G (J.graft x y) (.inr Q) = 0 := by
  apply (Q.zero (graft_mem h hx hy)).mpr
  rw [e]
  change seam J ∈ (forget (J.graft x y)).clusters
  rw [graft_forget]
  exact has_seam J hs _ _

def seam_line {Q : Cut n} (f : Q.val = seam J) : Line J (.inr Q) where
  role := .joint (.inl (some ⟨a,J.mark⟩)) (.inl none)
  mark _ _ _ _ _ e := nomatch e
  corr h := GluingFactor.right (seam_low h ht hs) / GluingFactor.left (seam_high h ht hs)
  sections := by
    intro C D G h r _ x y hx hy
    rw [seam_zero f h hx hy]
    change 0 = _ * ((0 : ℂ) * 0)
    rw [mul_zero,mul_zero]
  motion := by
    intro C C' D D' G G' h h' r _ x x' y y' g u hx hy hx' hy' e v
    have b := RootCurve.belongs hx' e
    have c := RootCurve.belongs hy' v
    have l := (seam_low h ht hs).motion (seam_low h' ht hs) (inner_aligned J x y) hy hy'
      (marking_same hs hy hy' v none).le (inner_balanced J g u) v
    have q := (seam_high h ht hs).motion (seam_high h' ht hs) (outer_aligned J x y) hx hx'
      (marking_same ht hx hx' e _).le (outer_balanced J g u) e
    rw [show (1 : Phase r).val.val = (1 : ℂ) from rfl,one_mul] at q
    rw [scale_node hn (graft_mem h hx hy) (graft_mem h' b c) _ (V:=h.inNode ht (D.top hs))
      (W:=h'.inNode ht (D'.top hs)) f f,Role.eval,scale_some ht hx b,scale_none]
    change _ * ((seam_low h' ht hs).root y' / (seam_high h' ht hs).root x') =
      ((seam_low h ht hs).root y / (seam_high h ht hs).root x) * _
    rw [div_mul_div_comm,l,q,
      show ((g.val ⟨a,J.mark⟩ ⟨a,J.mark⟩)⁻¹).val.val = _ from
        Units.val_inv_eq_inv_val (g.val ⟨a,J.mark⟩ ⟨a,J.mark⟩).val]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

def cut_line (J : Join t s n a) (Q : Cut n) : Line J (.inr Q) := by
  by_cases e : Q.val = seam J
  · exact seam_line e
  by_cases f : ∃ P : Cut t, Q.val = outerSet J P.val
  · exact left_cut_line f.choose_spec
  by_cases g : ∃ P : Cut s, Q.val = innerSet J P.val
  · exact right_cut_line g.choose_spec
  exact void_line J Q (fun h => no_cut h e f g)

def line (J : Join t s n a) : ∀ k, Line J k
  | .inl i => mark_line J i
  | .inr Q => cut_line J Q

end Sew

end LeanK6.Divisibility.RootAlgebra
end
