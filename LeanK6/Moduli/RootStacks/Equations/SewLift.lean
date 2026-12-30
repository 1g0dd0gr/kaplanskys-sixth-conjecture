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

public import LeanK6.Moduli.RootStacks.Equations.SewReassemble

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

open LeanK6.Divisibility.RootAlgebra.Frame

variable {x : Frame C r R} {y : Frame D r R} {x' : Frame C' r R} {y' : Frame D' r R}
    (u : Transport (glue J x y) (glue J x' y'))


variable [Fact (2 ≤ m)] {v : Frame T r R} {v' : Frame T' r R}

def ratio (c : v.base.Common v'.base) (k : Index m) : Rˣ :=
  c.weight Fact.out k * v'.coeff k / v.coeff k

theorem ratio_mul (c : v.base.Common v'.base) (k : Index m) :
    v.coeff k * ratio c k = c.weight Fact.out k * v'.coeff k := mul_div_cancel _ _

theorem ratio_eq (f : Transport v v') (k : Index m) :
    f.scale k ^ r = ratio f.base k :=
  mul_left_cancel ((f.linear k).trans (ratio_mul f.base k).symm)

include u

theorem common_left : x.base.Common x'.base :=
  ((common_weld (grafted J C D) (grafted J C' D')).mp u.base).1

theorem common_right : y.base.Common y'.base :=
  ((common_weld (grafted J C D) (grafted J C' D')).mp u.base).2

theorem lift_power (k : Index n) :
    u.scale k ^ r = (line J k).role.eval (ratio (common_left J u)) (ratio (common_right J u)) := by
  let b := common_left J u
  let c := common_right J u
  by_cases h : k = node J
  · subst k
    rw [node_role,Role.eval]
    exact Ratios.Clutch.tensor_power J u b c _ _ (ratio_mul b _) (ratio_mul c _)
  apply mul_left_cancel (a:=(glue J x y).coeff k)
  rw [u.linear]
  change (weld_common (grafted J C D) (grafted J C' D') b c).weight hn k *
    (((line J k).corr (grafted J C' D')).val x'.base y'.base *
      (line J k).role.eval x'.coeff y'.coeff) =
    (((line J k).corr (grafted J C D)).val x.base y.base *
      (line J k).role.eval x.coeff y.coeff) * (line J k).role.eval (ratio b) (ratio c)
  rw [← mul_assoc,(line J k).weight, mul_assoc,mul_assoc,Role.mul,Role.mul,
    funext (ratio_mul b),funext (ratio_mul c)]

def Choice := {v : Rˣ // v ^ r = ratio (common_left J u) (left J)}

variable (w : Choice J u)

def liftL : Transport x x' where
  base := common_left J u
  scale i := if i = left J then w.val else u.scale (leftSlot J i)
  linear i := by
    split
    next h => rw [h,w.property,ratio_mul]
    next h => rw [lift_power,left_role J _ h,Role.eval,ratio_mul]
  sections i := by
    split
    next h =>
      subst i
      change _ * x'.sectionVal (.inl (some ⟨a,J.mark⟩)) = x.sectionVal (.inl (some ⟨a,J.mark⟩))
      rw [x.mark,x'.mark,mul_zero]
    next h =>
      have d := u.sections (leftSlot J i)
      dsimp only [glue] at d
      rw [left_role J _ h] at d
      exact d

def liftR : Transport y y' where
  base := common_right J u
  scale i := if i = right s then w.val⁻¹ * u.scale (node J) else u.scale (rightSlot J i)
  linear i := by
    split
    next h =>
      rw [h,mul_pow,inv_pow,w.property,lift_power,node_role,Role.eval,inv_mul_cancel_left,ratio_mul]
    next h => rw [lift_power,right_role J _ h,Role.eval,ratio_mul]
  sections i := by
    split
    next h => rw [h,right,y.mark,y'.mark,mul_zero]
    next h =>
      have d := u.sections (rightSlot J i)
      dsimp only [glue] at d
      rw [right_role J _ h] at d
      exact d

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
