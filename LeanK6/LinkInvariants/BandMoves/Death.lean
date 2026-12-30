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

public import LeanK6.LinkInvariants.BandMoves.Moving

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

theorem above (s : Bool) (i j : End C) :
    Relates (play 1 (.cross s (Movies.flip i) j) (pin i) ≫ₚ play (pin j) (.cap i) 1)
      (play (pin (Movies.flip i)) (.cross (!s) j i) 1 ≫ₚ play 1 (.cap i) (pin j)) := by
  let z : ℝ := if s then 1 else -1
  have n : z ≠ 0 := by cases s <;> norm_num [z]
  let o := Movies.flip i
  have A := three_placed o j i z 0 z
  have B := three_placed j o i 0 z z
  have D := three_placed o i j z z 0
  have E := solo j 0 (by norm_num)
  have a : Seam (-3) 3 1 (.cross s o j) (pin i)
      [(o,-1,z),(j,-1,0),(i,2,z)] [(j,-1,0),(o,-1,z),(i,2,z)] := by
    refine ⟨-1,z,0,[],[(i,2,z)],by norm_num,?_,placed_empty ..,
      one_placed i z (by norm_num),rfl,rfl⟩
    cases s <;> norm_num [Depth,z]
  have b : Seam (-3) 3 (pin j) (.cap i) 1 [(j,-1,0),(o,1,z),(i,1,z)] [(j,-1,0)] :=
    ⟨1,z,0,[(j,-1,0)],[],by norm_num,trivial,
      one_placed j 0 (by norm_num),placed_empty ..,rfl,rfl⟩
  have c : Seam (-3) 3 (pin o) (.cross (!s) j i) 1
      [(o,-2,z),(j,1,0),(i,1,z)] [(o,-2,z),(i,1,z),(j,1,0)] := by
    refine ⟨1,0,z,[(o,-2,z)],[],by norm_num,?_,
      one_placed o z (by norm_num),placed_empty ..,rfl,rfl⟩
    cases s <;> norm_num [Depth,z]
  have d : Seam (-3) 3 1 (.cap i) (pin j) [(o,-1,z),(i,-1,z),(j,1,0)] [(j,1,0)] :=
    ⟨-1,z,0,[],[(j,1,0)],by norm_num,trivial,placed_empty ..,
      one_placed j 0 (by norm_num),rfl,rfl⟩
  have u : (1:ℝ) ∈ Ioo 0 2 := by norm_num
  have v : (3:ℝ) ∈ Ioo 2 4 := by norm_num
  have F := (Lays.play (c:=1) (e:=.cross s o j) (d:=pin i) A B u a).seq
    (Lays.play (c:=pin j) (e:=.cap i) (d:=1) B E v b)
  have G := (Lays.play (c:=pin o) (e:=.cross (!s) j i) (d:=1) A D u c).seq
    (Lays.play (c:=1) (e:=.cap i) (d:=pin j) D E v d)
  refine with_layouts (by norm_num) F G (death_shift i j n)
    (fork_distinct _ _ _ _ n (by norm_num)) (by simp [Distinct,singletonRow])
    (.cons _ (.swap _ _ [])) (.refl _) ?_ ?_
  · simp only [four,fork,singletonRow,o,wires_cons,wires_nil,sup_bot_eq]; ac_rfl
  · simp only [four,fork,singletonRow,o,wires_cons,wires_nil,sup_bot_eq]; ac_rfl

end LeanK6.Divisibility.Bands
end

