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

theorem turn (i : End C) {x : ℝ} (a : x ∈ Ioo (-3:ℝ) 3) (b : -x ∈ Ioo (-3:ℝ) 3) :
    let p := lift 4 (x,-3)
    let q := lift 4 (-x,3)
    let m := lift 1 (0,0)
    Deform (box (-3) 3 0 4 [] [(Movies.flip i,x,-3),(i,-x,3)])
      (arc i p m [lift 3 (0,-2),lift 2 (-x,-1)] ⊔ arc i m q [lift 2 (x,1),lift 3 (0,2)])
      (oriented i p m ⊔ oriented i m q) := by
  intro p q m
  have u : Route p m [lift 3 (0,-2),lift 2 (-x,-1)] := by
    norm_num [p,m,Route,Inner,b.1,b.2]
  have v : Route m q [lift 2 (x,1),lift 3 (0,2)] := by
    norm_num [q,m,Route,Inner,a.1,a.2]
  refine (u.fold v ⟨a,by norm_num [p]⟩ ⟨b,by norm_num [q]⟩ (by norm_num [Inner,m]) i).widen
    (zone_hook i a b ?_)
  norm_num

theorem hook (s : Bool) (d : C) :
    Relates (play 1 (.cup (d,true)) 1 ≫ₚ play 1 (.cross s (d,true) (d,false)) 1)
      (play 1 (.cup (d,false)) 1) := by
  let i : End C := (d,true)
  let j : End C := (d,false)
  let x : ℝ := if s then 1 else -1
  let y : ℝ := if s then 2 else -2
  let z : ℝ := if s then 3 else -3
  have A : Placed (-3) 3 (1 : Row C) [] := placed_empty ..
  have B : Placed (-3) 3 (pin i * pin j) [(i,-1,x),(j,1,-x)] :=
    ⟨rfl,by norm_num [Within],by norm_num [Rising]⟩
  have D : Placed (-3) 3 (pin j * pin i) [(j,-1,-z),(i,1,z)] :=
    ⟨rfl,by norm_num [Within],by norm_num [Rising]⟩
  have a : Seam (-3) 3 1 (.cup i) 1 [] [(i,0,0),(j,0,0)] :=
    ⟨0,0,0,[],[],by norm_num,trivial,placed_empty ..,placed_empty ..,rfl,rfl⟩
  have b : Seam (-3) 3 1 (.cross s i j) 1 [(i,0,y),(j,0,-y)] [(j,0,-y),(i,0,y)] := by
    refine ⟨0,y,-y,[],[],by norm_num,?_,placed_empty ..,placed_empty ..,rfl,rfl⟩
    cases s <;> norm_num [Depth,y]
  have c : Seam (-3) 3 1 (.cup j) 1 [] [(j,0,0),(i,0,0)] :=
    ⟨0,0,0,[],[],by norm_num,trivial,placed_empty ..,placed_empty ..,rfl,rfl⟩
  have p := Lays.play (c:=1) (e:=.cup i) (d:=1) A B (show (1:ℝ) ∈ Ioo 0 2 by norm_num) a
  have q := Lays.play (c:=1) (e:=.cross s i j) (d:=1) B D (show (3:ℝ) ∈ Ioo 2 4 by norm_num) b
  have r := Lays.play (c:=1) (e:=.cup j) (d:=1) A D (show (1:ℝ) ∈ Ioo 0 4 by norm_num) c
  cases s
  · have w := turn j (x:=1) (by norm_num) (by norm_num)
    simp only [x,y,z,Bool.false_eq_true,ite_false,neg_neg] at p q r
    refine with_layouts (by norm_num) (p.seq q) r w (by simp [Distinct])
      (by norm_num [Distinct,Movies.flip]) (.refl _) (.swap _ _ []) ?_ ?_ <;>
      simp only [i,j,arc,oriented,wires_cons,wires_nil,sup_bot_eq,bot_sup_eq,ite_true,
        Bool.false_eq_true,ite_false] <;> ac_rfl
  have w := turn i (x:=-1) (by norm_num) (by norm_num)
  simp only [x,y,z,ite_true] at p q r
  simp only [neg_neg] at w
  refine with_layouts (by norm_num) (p.seq q) r w (by simp [Distinct])
    (by norm_num [Distinct,Movies.flip]) (.refl _) (.refl _) ?_ ?_ <;>
    simp only [i,j,arc,oriented,wires_cons,wires_nil,sup_bot_eq,bot_sup_eq,ite_true,
      Bool.false_eq_true,ite_false]; ac_rfl

end LeanK6.Divisibility.Bands
end

