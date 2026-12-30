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

theorem below (s : Bool) (i j : End C) :
    Relates (play 1 (.cup i) (pin j) ≫ₚ play (pin i) (.cross s (Movies.flip i) j) 1)
      (play (pin j) (.cup i) 1 ≫ₚ play 1 (.cross (!s) j i) (pin (Movies.flip i))) := by
  let z : ℝ := if s then 1 else -1
  have n : z ≠ 0 := by cases s <;> norm_num [z]
  let o := Movies.flip i
  have A := solo j 0 (by norm_num)
  have B := three_placed i o j z z 0
  have D := three_placed j i o 0 z z
  have E := three_placed i j o z 0 z
  have a : Seam (-3) 3 1 (.cup i) (pin j) [(j,1,0)] [(i,-1,z),(o,-1,z),(j,1,0)] :=
    ⟨-1,z,0,[],[(j,1,0)],by norm_num,trivial,placed_empty ..,
      one_placed j 0 (by norm_num),rfl,rfl⟩
  have b : Seam (-3) 3 (pin i) (.cross s o j) 1
      [(i,-2,z),(o,1,z),(j,1,0)] [(i,-2,z),(j,1,0),(o,1,z)] := by
    refine ⟨1,z,0,[(i,-2,z)],[],by norm_num,?_,
      one_placed i z (by norm_num),placed_empty ..,rfl,rfl⟩
    cases s <;> norm_num [Depth,z]
  have c : Seam (-3) 3 (pin j) (.cup i) 1 [(j,-1,0)] [(j,-1,0),(i,1,z),(o,1,z)] :=
    ⟨1,z,0,[(j,-1,0)],[],by norm_num,trivial,
      one_placed j 0 (by norm_num),placed_empty ..,rfl,rfl⟩
  have d : Seam (-3) 3 1 (.cross (!s) j i) (pin o)
      [(j,-1,0),(i,-1,z),(o,2,z)] [(i,-1,z),(j,-1,0),(o,2,z)] := by
    refine ⟨-1,0,z,[],[(o,2,z)],by norm_num,?_,placed_empty ..,
      one_placed o z (by norm_num),rfl,rfl⟩
    cases s <;> norm_num [Depth,z]
  have u : (1:ℝ) ∈ Ioo 0 2 := by norm_num
  have v : (3:ℝ) ∈ Ioo 2 4 := by norm_num
  have F := (Lays.play (c:=1) (e:=.cup i) (d:=pin j) A B u a).seq
    (Lays.play (c:=pin i) (e:=.cross s o j) (d:=1) B E v b)
  have G := (Lays.play (c:=pin j) (e:=.cup i) (d:=1) A D u c).seq
    (Lays.play (c:=1) (e:=.cross (!s) j i) (d:=pin o) D E v d)
  refine with_layouts (by norm_num) F G (birth_shift i j n)
    (by simp [Distinct,singletonRow]) (fork_distinct _ _ _ _ n (by norm_num))
    (.refl _) (.cons _ (.swap _ _ [])) ?_ ?_
  · simp only [four,fork,singletonRow,o,wires_cons,wires_nil,sup_bot_eq]; ac_rfl
  · simp only [four,fork,singletonRow,o,wires_cons,wires_nil,sup_bot_eq]; ac_rfl

end LeanK6.Divisibility.Bands
end

