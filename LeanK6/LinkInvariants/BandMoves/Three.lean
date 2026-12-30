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

public import LeanK6.LinkInvariants.BandMoves.Double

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

abbrev Level (C : Type) := End C × ℝ

def atX (i : Level C) (x : ℝ) : Post C := (i.1,x,i.2)

def tri (i j k : Level C) (x y z : ℝ) : Lineup C := [atX i x,atX j y,atX k z]

def normal (i j k : Level C) : Lineup C := tri i j k (-2) 0 2

theorem normal_placed (i j k : Level C) :
    Placed (-3) 3 (pin i.1 * pin j.1 * pin k.1) (normal i j k) := by
  refine ⟨rfl,?_,?_⟩ <;>norm_num [Within,Rising,normal,tri,atX]

theorem cross_front (i j z : Level C) (s : j.2 < i.2) (p : m ∈ Ioo h k) :
    Lays (-3) 3 (.play 1 (.cross true i.1 j.1) (pin z.1)) h k
      (normal i j z) (normal j i z)
      (wires h m (normal i j z) (tri i j z (-1) (-1) 2) ⊔
       wires m k (tri j i z (-1) (-1) 2) (normal j i z)) := by
  refine Lays.play (c:=_) (d:=_) (e:=_) ?_ ?_ p ?_
  · exact normal_placed ..
  · exact normal_placed ..
  refine ⟨-1,i.2,j.2,[],[atX z 2],by norm_num,s,placed_empty ..,?_,rfl,rfl⟩
  exact ⟨rfl,by norm_num [Within,atX],by simp [Rising]⟩

theorem cross_back (i j z : Level C) (s : z.2 < j.2) (p : m ∈ Ioo h k) :
    Lays (-3) 3 (.play (pin i.1) (.cross true j.1 z.1) 1) h k
      (normal i j z) (normal i z j)
      (wires h m (normal i j z) (tri i j z (-2) 1 1) ⊔
       wires m k (tri i z j (-2) 1 1) (normal i z j)) := by
  refine Lays.play (c:=_) (d:=_) (e:=_) ?_ ?_ p ?_
  · exact normal_placed ..
  · exact normal_placed ..
  refine ⟨1,j.2,z.2,[atX i (-2)],[],by norm_num,s,?_,placed_empty ..,rfl,rfl⟩
  exact ⟨rfl,by norm_num [Within,atX],by simp [Rising]⟩

theorem tri_shelf (i j k : Level C) (a : j.2 < i.2) (b : k.2 < j.2)
    (u : x ∈ Ioo (-3:ℝ) 3) (v : y ∈ Ioo (-3:ℝ) 3) (w : z ∈ Ioo (-3:ℝ) 3) :
    Shelf (-3) 3 [i,j,k] (tri i j k x y z) := by
  refine ⟨rfl,?_,?_⟩
  · simpa [tri,Within,atX] using And.intro u (And.intro v w)
  simp [a.ne',b.ne',(b.trans a).ne']

end LeanK6.Divisibility.Bands
end

