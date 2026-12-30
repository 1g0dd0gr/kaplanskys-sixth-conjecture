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

public import LeanK6.LinkInvariants.BandMoves.Three

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Bands
open Strands LinkApprox Movies Set
open Braiding (Row strand cells)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D I J : Type} {a b c d : Row C} {s t u v L R h k m x y z : ℝ}
   {p q w : E3}

open Raw

set_option maxHeartbeats 1900000 in
theorem triple (i j k : End C) :
    Relates (play 1 (.cross true i j) (pin k) ≫ₚ play (pin j) (.cross true i k) 1 ≫ₚ
        play 1 (.cross true j k) (pin i))
        (play (pin i) (.cross true j k) 1 ≫ₚ play 1 (.cross true i k) (pin j) ≫ₚ
        play (pin k) (.cross true i j) 1) := by
  let u : Level C := (i,1)
  let v : Level C := (j,0)
  let w : Level C := (k,-1)
  have a : v.2 < u.2 := zero_lt_one
  have b : w.2 < v.2 := neg_one_lt_zero
  have c : w.2 < u.2 := b.trans a
  have t0 : (0:ℝ) < 1 := by norm_num
  have t1 : (1:ℝ) < 2 := by norm_num
  have t2 : (2:ℝ) < 3 := by norm_num
  have t3 : (3:ℝ) < 4 := by norm_num
  have t4 : (4:ℝ) < 5 := by norm_num
  have t5 : (5:ℝ) < 6 := by norm_num
  have h₁ : (1:ℝ) ∈ Ioo 0 2 := ⟨t0,t1⟩
  have h₂ : (3:ℝ) ∈ Ioo 2 4 := ⟨t2,t3⟩
  have h₃ : (5:ℝ) ∈ Ioo 4 6 := ⟨t4,t5⟩
  have layout₁ := (cross_front u v w a h₁).seq
    ((cross_back v u w c h₂).seq (cross_front v w u b h₃))
  have layout₂ := (cross_back u v w b h₁).seq
    ((cross_front u w v c h₂).seq (cross_back w u v a h₃))
  have shelf (x y z : ℝ) := @tri_shelf C x y z u v w a b
  have p0 := shelf (-2) 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p1 := shelf (-1) (-1) 2 (by norm_num) (by norm_num) (by norm_num)
  have p2 := shelf 0 (-2) 2 (by norm_num) (by norm_num) (by norm_num)
  have p3 := shelf 1 (-2) 1 (by norm_num) (by norm_num) (by norm_num)
  have p4 := shelf 2 (-2) 0 (by norm_num) (by norm_num) (by norm_num)
  have p5 := shelf 2 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  have p6 := shelf 2 0 (-2) (by norm_num) (by norm_num) (by norm_num)
  have p := ((Straight.wire t0 p0 p1).join (.wire t1 p1 p2)).join
    (((Straight.wire t2 p2 p3).join (.wire t3 p3 p4)).join
    ((Straight.wire t4 p4 p5).join (.wire t5 p5 p6)))
  have q0 := shelf (-2) 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q1 := shelf (-2) 1 1 (by norm_num) (by norm_num) (by norm_num)
  have q2 := shelf (-2) 2 0 (by norm_num) (by norm_num) (by norm_num)
  have q3 := shelf (-1) 2 (-1) (by norm_num) (by norm_num) (by norm_num)
  have q4 := shelf 0 2 (-2) (by norm_num) (by norm_num) (by norm_num)
  have q5 := shelf 1 1 (-2) (by norm_num) (by norm_num) (by norm_num)
  have q6 := shelf 2 0 (-2) (by norm_num) (by norm_num) (by norm_num)
  have q := ((Straight.wire t0 q0 q1).join (.wire t1 q1 q2)).join
    (((Straight.wire t2 q2 q3).join (.wire t3 q3 q4)).join
    ((Straight.wire t4 q4 q5).join (.wire t5 q5 q6)))
  refine straight_same (l:=normal u v w) (r:=tri u v w 2 0 (-2))
    (code:=[u,v,w]) (by norm_num) layout₁ layout₂ (Straight.congr p ?_) (Straight.congr q ?_) (.refl _) ?_
  · simp only [normal,tri,atX,wires_cons,wires_nil,sup_bot_eq]; ac_rfl
  · simp only [normal,tri,atX,wires_cons,wires_nil,sup_bot_eq]; ac_rfl
  exact (List.reverse_perm (normal w v u))

end LeanK6.Divisibility.Bands
end

