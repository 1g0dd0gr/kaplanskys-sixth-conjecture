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

public import LeanK6.LinkInvariants.BandMoves.Enclose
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

theorem straighten (i : End C) :
    Relates (play 1 (.cup i) (pin i) ≫ₚ play (pin i) (.cap i) 1) (idle (pin i)) := by
  let o := Movies.flip i
  have x : ((1,-4) : Loc).1 ∈ Ioo (-3:ℝ) 3 := by norm_num
  have y : ((0,4) : Loc).1 ∈ Ioo (-3:ℝ) 3 := by norm_num
  have A := one_placed i (-4) x
  have B := three_placed i o i 2 0 (-2)
  have D := one_placed i 4 y
  have a : Seam (-3) 3 1 (.cup i) (pin i)
      [(i,1,-3)] [(i,-1,1),(o,-1,1),(i,1,-3)] :=
    ⟨-1,1,0,[],[(i,1,-3)],by norm_num,trivial,placed_empty ..,
      one_placed i (-3) (by norm_num),rfl,rfl⟩
  have b : Seam (-3) 3 (pin i) (.cap i) 1
      [(i,-2,3),(o,1,-1),(i,1,-1)] [(i,-2,3)] :=
    ⟨1,-1,0,[(i,-2,3)],[],by norm_num,trivial,
      one_placed i 3 (by norm_num),placed_empty ..,rfl,rfl⟩
  have p := Lays.play (c:=1) (e:=.cup i) (d:=pin i) A B
    (show (1:ℝ) ∈ Ioo 0 2 by norm_num) a
  have q := Lays.play (c:=pin i) (e:=.cap i) (d:=1) B D
    (show (3:ℝ) ∈ Ioo 2 4 by norm_num) b
  let l := [lift 1 (1,-3),lift 2 (2,-2),lift 3 (1,-1),lift 2 (0,0),lift 1 (-1,1),
    lift 2 (-2,2),lift 3 (-2,3)]
  have m := through i x y (l:=l) (by norm_num [l,Route,Inner])
  refine with_layouts (by norm_num) (p.seq q) (.idle (by norm_num) A D) m
    (by simp [Distinct]) (by simp [Distinct]) (.refl _) (.refl _) ?_ rfl
  simp only [l,o,arc,wires_cons,wires_nil,sup_bot_eq,reverse_oriented]
  ac_rfl

theorem straighten' (i : End C) :
    Relates (play (pin (Movies.flip i)) (.cup i) 1 ≫ₚ play 1 (.cap i) (pin (Movies.flip i)))
      (idle (pin (Movies.flip i))) := by
  let o := Movies.flip i
  have x : ((-1,-4) : Loc).1 ∈ Ioo (-3:ℝ) 3 := by norm_num
  have y : ((0,4) : Loc).1 ∈ Ioo (-3:ℝ) 3 := by norm_num
  have A := one_placed o (-4) x
  have B := three_placed o i o (-2) 0 2
  have D := one_placed o 4 y
  have a : Seam (-3) 3 (pin o) (.cup i) 1
      [(o,-1,-3)] [(o,-1,-3),(i,1,1),(o,1,1)] :=
    ⟨1,1,0,[(o,-1,-3)],[],by norm_num,trivial,
      one_placed o (-3) (by norm_num),placed_empty ..,rfl,rfl⟩
  have b : Seam (-3) 3 1 (.cap i) (pin o)
      [(o,-1,-1),(i,-1,-1),(o,2,3)] [(o,2,3)] :=
    ⟨-1,-1,0,[],[(o,2,3)],by norm_num,trivial,placed_empty ..,
      one_placed o 3 (by norm_num),rfl,rfl⟩
  have p := Lays.play (c:=pin o) (e:=.cup i) (d:=1) A B
    (show (1:ℝ) ∈ Ioo 0 2 by norm_num) a
  have q := Lays.play (c:=1) (e:=.cap i) (d:=pin o) B D
    (show (3:ℝ) ∈ Ioo 2 4 by norm_num) b
  let l := [lift 1 (-1,-3),lift 2 (-2,-2),lift 3 (-1,-1),lift 2 (0,0),lift 1 (1,1),
    lift 2 (2,2),lift 3 (2,3)]
  have m := through o x y (l:=l) (by norm_num [l,Route,Inner])
  refine with_layouts (by norm_num) (p.seq q) (.idle (by norm_num) A D) m
    (by simp [Distinct]) (by simp [Distinct]) (.refl _) (.refl _) ?_ rfl
  simp only [l,o,arc,wires_cons,wires_nil,sup_bot_eq,reverse_oriented]
  ac_rfl

end LeanK6.Divisibility.Bands
end

