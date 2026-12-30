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

public import LeanK6.LinkInvariants.BandMoves.Meeting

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

theorem birth_shift (i j : End C) (n : z ≠ 0) :
    let f := fork i (Movies.flip i) j z
    let l := singletonRow j
    Deform (box (-3) 3 0 4 (l 0) (f (-2) 2 0))
      (four (l 0) (l 1) (f (-1) (-1) 1) (f (-2) 0 2)
        (f (-2) 0 2) (f (-2) 1 1) (f (-2) 1 1) (f (-2) 2 0))
      (four (l 0) (l (-1)) (f 1 1 (-1)) (f 0 2 (-2))
        (f 0 2 (-2)) (f (-1) 2 (-1)) (f (-1) 2 (-1)) (f (-2) 2 0)) := by
  intro f l
  have a := cup_move i j n (a:=(-1)) (b:=1) (by norm_num) (by norm_num)
  have u := solo j 0 (by norm_num)
  have v := solo j 1 (by norm_num)
  have w := solo j (-1) (by norm_num)
  have x := spread i (Movies.flip i) j z (x:=(-2)) (y:=0) (t:=2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y := spread i (Movies.flip i) j z (x:=0) (y:=2) (t:=(-2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p := spread i (Movies.flip i) j z (x:=(-2)) (y:=1) (t:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q := spread i (Movies.flip i) j z (x:=(-1)) (y:=2) (t:=(-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := spread i (Movies.flip i) j z (x:=(-2)) (y:=2) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine four_move (single_shift (by norm_num) j u v u w) (shift_of (by norm_num) rfl rfl
    (fun t => (a t).1.toSpread (x.move y t) n)) (spread_shift (by norm_num) n x p y q)
    (spread_shift (by norm_num) n p r q r) (fun t => (a t).2)
    (fun t => (x.move y t).matches n) (fun t => (p.move q t).matches n)

theorem death_shift (i j : End C) (n : z ≠ 0) :
    let f := fork (Movies.flip i) i j z
    let l := singletonRow j
    Deform (box (-3) 3 0 4 (f (-2) 2 0) (l 0))
      (four (f (-2) 2 0) (f (-1) 2 (-1)) (f (-1) 2 (-1)) (f 0 2 (-2))
        (f 0 2 (-2)) (f 1 1 (-1)) (l (-1)) (l 0))
      (four (f (-2) 2 0) (f (-2) 1 1) (f (-2) 1 1) (f (-2) 0 2)
        (f (-2) 0 2) (f (-1) (-1) 1) (l 1) (l 0)) := by
  intro f l
  have a := cap_move i j n (a:=1) (b:=(-1)) (by norm_num) (by norm_num)
  have u := solo j 0 (by norm_num)
  have v := solo j 1 (by norm_num)
  have w := solo j (-1) (by norm_num)
  have x := spread (Movies.flip i) i j z (x:=(-2)) (y:=0) (t:=2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y := spread (Movies.flip i) i j z (x:=0) (y:=2) (t:=(-2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p := spread (Movies.flip i) i j z (x:=(-2)) (y:=1) (t:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q := spread (Movies.flip i) i j z (x:=(-1)) (y:=2) (t:=(-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := spread (Movies.flip i) i j z (x:=(-2)) (y:=2) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine four_move (spread_shift (by norm_num) n r q r p) (spread_shift (by norm_num) n q y p x)
    (shift_of (by norm_num) rfl rfl (fun t => (y.move x t).toCap (a t).1 n))
    (single_shift (by norm_num) j w u v u) (fun t => (q.move p t).matches n)
    (fun t => (y.move x t).matches n) (fun t => (a t).2)


theorem with_layouts {F G : Raw C a b} {l r f g : Lineup C} {P Q P' Q' : Pattern C}
    (a : L < R) (p : Lays L R F h k f g P') (q : Lays L R G h k f g Q')
    (u : Deform (box L R h k l r) P Q) (v : Distinct l) (w : Distinct r)
    (t : l.Perm f) (s : r.Perm g) (e : P = P') (d : Q = Q') :
    Relates F G := by
  rw [perm_box v w t s,e,d] at u
  exact ⟨_,_,_,_,_,_,_,_,a,p,q,u⟩

theorem one_placed (i : End C) (z : ℝ) (h : x ∈ Ioo L R) :
    Placed L R (pin i) [(i,x,z)] :=
  ⟨rfl,by simpa [Within] using h,by simp [Rising]⟩

theorem three_placed (i j k : End C) (x y z : ℝ) :
    Placed (-3) 3 (pin i * pin j * pin k) [(i,-2,x),(j,0,y),(k,2,z)] :=
  ⟨rfl,by norm_num [Within],by norm_num [Rising]⟩

end LeanK6.Divisibility.Bands
end

