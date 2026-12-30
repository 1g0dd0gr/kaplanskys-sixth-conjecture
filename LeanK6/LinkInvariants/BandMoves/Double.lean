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

public import LeanK6.LinkInvariants.BandMoves.Straight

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

theorem cancel (s : Bool) (i j : End C) :
    Relates (play 1 (.cross s i j) 1 ≫ₚ play 1 (.cross (!s) j i) 1)
      (idle (pin i * pin j)) := by
  let z : ℝ := if s then 1 else -1
  have n : z ≠ 0 := by cases s <;>norm_num [z]
  let x : Lineup C := [(i,-1,z),(j,1,0)]
  let y : Lineup C := [(j,-1,0),(i,1,z)]
  let y' : Lineup C := [(i,1,z),(j,-1,0)]
  let u : Lineup C := [(i,0,z),(j,0,0)]
  let v : Lineup C := [(j,0,0),(i,0,z)]
  have X : Placed (-2) 2 (pin i * pin j) x := by
    refine ⟨rfl,?_,?_⟩ <;> norm_num [x,Within,Rising]
  have Y : Placed (-2) 2 (pin j * pin i) y := by
    refine ⟨rfl,?_,?_⟩ <;> norm_num [y,Within,Rising]
  have a : Seam (-2) 2 1 (.cross s i j) 1 u v := by
    refine ⟨0,z,0,[],[],by norm_num,?_,placed_empty ..,placed_empty ..,rfl,rfl⟩
    cases s <;>norm_num [Depth,z]
  have b : Seam (-2) 2 1 (.cross (!s) j i) 1 v u := by
    refine ⟨0,0,z,[],[],by norm_num,?_,placed_empty ..,placed_empty ..,rfl,rfl⟩
    cases s <;>norm_num [Depth,z]
  have p := Lays.play (e:=Step.cross s i j) (c:=1) (d:=1) X Y
    (show (1:ℝ) ∈ Ioo 0 2 by norm_num) a
  have q := Lays.play (e:=Step.cross (!s) j i) (c:=1) (d:=1) Y X
    (show (3:ℝ) ∈ Ioo 2 4 by norm_num) b
  let code := [(i,z),(j,(0:ℝ))]
  have x₀ : Shelf (-2) 2 code x := by
    refine ⟨rfl,X.inside,?_⟩;simp [code,n]
  have x₁ : Shelf (-2) 2 code u :=
    ⟨rfl,by norm_num [u,Within],x₀.rank⟩
  have x₂ : Shelf (-2) 2 code y' :=
    ⟨rfl,by norm_num [y',Within],x₀.rank⟩
  have w := ((Straight.wire (show (0:ℝ) < 1 by norm_num) x₀ x₁).join
    (.wire (show (1:ℝ) < 2 by norm_num) x₁ x₂)).join
    ((Straight.wire (show (2:ℝ) < 3 by norm_num) x₂ x₁).join
      (.wire (show (3:ℝ) < 4 by norm_num) x₁ x₀))
  have e : wires 1 2 u y' = wires 1 2 v y := by
    simp only [u,y',v,y,wires_cons,wires_nil,sup_bot_eq]
    exact sup_comm _ _
  have f : wires 2 3 y' u = wires 2 3 y v := by
    simp only [u,y',v,y,wires_cons,wires_nil,sup_bot_eq]
    exact sup_comm _ _
  rw [e,f] at w
  exact ⟨_,_,_,_,_,_,_,_,by norm_num,p.seq q,Lays.idle (by norm_num) X X,w.deform⟩

end LeanK6.Divisibility.Bands
end

