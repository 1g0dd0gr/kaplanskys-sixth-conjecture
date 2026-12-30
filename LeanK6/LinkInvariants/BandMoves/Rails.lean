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

public import LeanK6.LinkInvariants.BandMoves.Fork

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

variable {l r f g : Lineup C} {P Q : Pattern C} {i j : End C} {u v : Loc} {b₀ : Bool}

variable {F : Raw C a b} {G : Raw C b c} {e : Step C a b}

variable {o : End C}

structure Spread (i j o : End C) (z : ℝ) (l : Lineup C) : Prop where
  strands : Fork i j o z l
  space : Within (-3) 3 l

structure EndCap (i j o : End C) (z : ℝ) (l : Lineup C) : Prop where
  fold : Apex i j o z l
  space : Within (-3) 3 l
  ready : Ready l

theorem Spread.colors (x : Spread i j o z l) : tags l = [i,j,o] := by
  obtain ⟨_,_,_,rfl,_⟩ := x.strands
  rfl

theorem EndCap.colors (x : EndCap i j o z l) : tags l = [i,j,o] := by
  obtain ⟨_,_,rfl⟩ := x.fold
  rfl

theorem Spread.move (u : Spread i j o z l) (v : Spread i j o z r) (a : Tick) :
    Spread i j o z (vary l r a) :=
  ⟨u.strands.move v.strands a.2,u.space.mix_in v.space (u.colors.trans v.colors.symm) a.2⟩

theorem Spread.matches (u : Spread i j o z l) (n : z ≠ 0) : Mates l l :=
  (u.strands.distinct n).mates

theorem Spread.toSpread (u : Spread i j o z l) (v : Spread i j o z r) (n : z ≠ 0) :
    Safe (-3) 3 l r :=
  ⟨u.colors.trans v.colors.symm,u.space,v.space,(u.matches n).ready.1,(v.matches n).ready.1,
    fun _ t => (u.strands.move v.strands (Ioo_subset_Icc_self t)).distinct n⟩

theorem Spread.toCap (u : Spread i j o z l) (v : EndCap i j o z r) (n : z ≠ 0) :
    Safe (-3) 3 l r :=
  ⟨u.colors.trans v.colors.symm,u.space,v.space,(u.matches n).ready.1,v.ready,
    fun _ t => (u.strands.after v.fold t).2.distinct n⟩

theorem EndCap.toSpread (u : EndCap i j o z l) (v : Spread i j o z r) (n : z ≠ 0) :
    Safe (-3) 3 l r :=
  ⟨u.colors.trans v.colors.symm,u.space,v.space,u.ready,(v.matches n).ready.1,
    fun _ t => (v.strands.after u.fold t).1.distinct n⟩

def Shift (h k : ℝ) (l r f g : Lineup C) : Prop :=
  Transition (-3) 3 h k h k l r f g (wires h k l r) (wires h k f g)

theorem shift_of (a : h < k) (u : tags l = tags f) (v : tags r = tags g)
    (w : ∀ t : Tick, Safe (-3) 3 (vary l f t) (vary r g t)) : Shift h k l r f g := by
  have e := (w 0).tags_eq
  simp only [vary,tags_mix u,tags_mix v] at e
  exact transition_wires e u v a a w

theorem spread_shift (a : h < k) (n : z ≠ 0)
    (u : Spread i j o z l) (v : Spread i j o z r)
    (p : Spread i j o z f) (q : Spread i j o z g) : Shift h k l r f g :=
  shift_of a (u.colors.trans p.colors.symm) (v.colors.trans q.colors.symm)
    fun t => (u.move p t).toSpread (v.move q t) n

theorem single_shift (a : h < k) (i : End C)
    (A : Placed (-3) 3 (pin i) l) (B : Placed (-3) 3 (pin i) r)
    (E : Placed (-3) 3 (pin i) f) (F : Placed (-3) 3 (pin i) g) :
    Shift h k l r f g :=
  shift_of a (A.colors.trans E.colors.symm) (B.colors.trans F.colors.symm)
    fun t => (A.mix_in E t.2).safe (B.mix_in F t.2)

theorem spread (i j o : End C) (z : ℝ) (a : x ∈ Ioo (-3:ℝ) 3) (b : y ∈ Ioo (-3:ℝ) 3)
    (c : t ∈ Ioo (-3:ℝ) 3) (w : x < y) : Spread i j o z (fork i j o z x y t) := by
  refine ⟨⟨x,y,t,rfl,w⟩,?_⟩
  simpa [Within,fork] using And.intro a (And.intro b c)

end LeanK6.Divisibility.Bands
end

