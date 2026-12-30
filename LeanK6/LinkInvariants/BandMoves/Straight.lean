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

public import LeanK6.LinkInvariants.BandMoves.Shelf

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

variable {code : List (End C × ℝ)}

theorem Transition.deform (u : Transition L R h k h k l r l r P Q) :
    Deform (box L R h k l r) P Q := by
  obtain ⟨_,a,b,c⟩ := u
  simp only [clock,vary,blend_self,mix_self] at a
  exact a.deform b c

theorem Shelf.remove (x : Shelf L R code l) (y : Shelf L R code f)
    (z : Shelf L R code r) (p : h < m) (q : m < k) :
    Deform (box L R h k l r) (wires h m l f ⊔ wires m k f r) (wires h k l r) := by
  have k₀ := blend_strict (p.trans q) in_half
  have u := x.mix_in z (Ioo_subset_Icc_self in_half)
  have a := transition_wires (x.colors.trans y.colors.symm) rfl
    (y.colors.trans u.colors.symm) p k₀.1 (L:=L) (R:=R)
    (fun i => (x.mix_in x i.2).safe (y.mix_in u i.2))
  have b := transition_wires (y.colors.trans z.colors.symm)
    (y.colors.trans u.colors.symm) rfl q k₀.2 (L:=L) (R:=R)
    (fun i => (y.mix_in u i.2).safe (z.mix_in z i.2))
  rw [divide_wires (x.colors.trans z.colors.symm) h k in_half]
  exact (a.merge b ⟨p,q⟩ k₀ (fun i => (y.mix_in u i.2).distinct.mates)).deform

structure Straight (L R : ℝ) (code : List (End C × ℝ)) (h k : ℝ)
    (l r : Lineup C) (P : Pattern C) : Prop where
  height : h < k
  low : Shelf L R code l
  high : Shelf L R code r
  deform : Deform (box L R h k l r) P (wires h k l r)

theorem Straight.wire (p : h < k) (x : Shelf L R code l) (y : Shelf L R code r) :
    Straight L R code h k l r (wires h k l r) :=
  ⟨p,x,y,((x.safe y).draw p).refl⟩

theorem Straight.join (x : Straight L R code h m l f P) (y : Straight L R code m k f r Q) :
    Straight L R code h k l r (P ⊔ Q) :=
  ⟨x.height.trans y.height,x.low,y.high,(x.deform.merge y.deform
    (box_stack x.height y.height x.high.distinct.mates)).trans
      (x.low.remove x.high y.high x.height y.height)⟩

theorem Straight.congr (x : Straight L R code h k l r P) (e : P = Q) :
    Straight L R code h k l r Q := e ▸ x

theorem straight_same {F' : Raw C a b} {l' r' : Lineup C}
    (t : L < R) (u : Lays L R F h k l' r' P) (v : Lays L R F' h k l' r' Q)
    (x : Straight L R code h k l r P) (y : Straight L R code h k l r Q)
    (p : l.Perm l') (q : r.Perm r') :
    Relates F F' := by
  refine ⟨_,_,_,_,_,_,_,_,t,u,v,?_⟩
  rw [← perm_box x.low.distinct x.high.distinct p q]
  exact x.deform.trans y.deform.symm

end LeanK6.Divisibility.Bands
end

