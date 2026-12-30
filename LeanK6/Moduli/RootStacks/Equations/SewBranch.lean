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

public import LeanK6.Moduli.RootStacks.Equations.SewDivisor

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


variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


variable [NeZero r]

variable {x : Coarse C R} {y : Coarse D R} {z : Frame G r R}
    (e : (weld (grafted J C D) x y).Common z.base) (u : z.sectionVal (node J) = 0)


omit [Fact (2 ≤ n)] in
theorem left_node : leftSlot J (left J) = node J := by
  rw [left,leftSlot,ite_eq_left rfl]

omit [Fact (2 ≤ n)] in
theorem right_node : rightSlot J (right s) = node J := rfl

def target (k : Index n) : Rˣ :=
  e.weight hn k * z.coeff k / ((line J k).corr (grafted J C D)).val x y

omit [NeZero r] in
theorem target_power (k : Index n) :
    (target J e k : R) * z.sectionVal k ^ r = (line J k).role.eval x.sectionAt y.sectionAt := by
  let v := ((line J k).corr (grafted J C D)).val x y
  have b : v * target J e k = e.weight hn k * z.coeff k := mul_div_cancel _ _
  apply v.isUnit.mul_right_inj.mp
  rw [← mul_assoc,← Units.val_mul,b,Units.val_mul,mul_assoc,z.power,e.weight_section]
  exact (line J k).section_ring _ x y

def branchL : Frame C r R where
  base := x
  coeff i := if i = left J then 1 else target J e (leftSlot J i)
  sectionVal i := z.sectionVal (leftSlot J i)
  power i := by
    by_cases b : i = left J
    · subst i
      rw [left_node,u,zero_pow (NeZero.ne r),mul_zero]
      rfl
    rw [ite_eq_right b,target_power,left_role J _ b]
    rfl
  mark i := by
    cases i with
    | none => exact z.mark _
    | some i =>
      rw [leftSlot]
      split
      · exact u
      exact z.mark _

def branchR : Frame D r R where
  base := y
  coeff j := target J e (rightSlot J j)
  sectionVal j := z.sectionVal (rightSlot J j)
  power j := by
    by_cases b : j = right s
    · subst j
      rw [right_node,u,zero_pow (NeZero.ne r),mul_zero]
      rfl
    rw [target_power,right_role J _ b]
    rfl
  mark j := by
    cases j with
    | none => exact u
    | some j => exact z.mark _

include u
theorem retained (k : Index n) (d : (line J k).role ≠ .empty) :
    (line J k).role.eval (branchL J e u).coeff (branchR J e u).coeff = target J e k ∧
      (glue J (branchL J e u) (branchR J e u)).sectionVal k = z.sectionVal k := by
  rcases relevant J k with rfl|⟨i,b,rfl⟩|⟨j,b,rfl⟩|w
  · dsimp only [glue,branchL,branchR]
    rw [node_role]
    simp only [Role.eval,left_node,right_node,ite_true,one_mul,u,mul_zero]
    exact ⟨trivial,trivial⟩
  · dsimp only [glue,branchL,branchR]
    rw [left_role J _ b]
    simp only [Role.eval,ite_eq_right b]
    exact ⟨trivial,trivial⟩
  · dsimp only [glue,branchL,branchR]
    rw [right_role J _ b]
    exact ⟨rfl,rfl⟩
  exact (d w).elim

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
