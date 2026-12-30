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

public import LeanK6.LinkInvariants.BandMoves.Room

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

def Relates (F G : Raw C a b) : Prop :=
  ∃ (L R h k : ℝ) (l r : Lineup C) (P Q : Pattern C), L < R ∧
    Lays L R F h k l r P ∧ Lays L R G h k l r Q ∧ Deform (box L R h k l r) P Q

variable {F' F'' : Raw C a b} {G' : Raw C b c} {h' k' : ℝ}

theorem around (i : L < x) (j : y < R) (m : h < h') (n : k' < k)
    (u : Lays x y F h' k' f g P) (v : Lays L R F h k l r Q) :
    Deform (box L R h k l r) Q (wires h h' l f ⊔ P ⊔ wires k' k g r) :=
  v.collar ((Lays.idle m v.low (u.low.widen i.le j.le)).seq
    (u.widen i.le j.le) |>.seq (.idle n (u.high.widen i.le j.le) v.high))

theorem enlarge (i : L < x) (j : y < R) (m : h < h') (n : k' < k)
    (u : Lays x y F h' k' f g P) (v : Lays x y F' h' k' f g Q)
    (w : Deform (box x y h' k' f g) P Q) {P' Q' : Pattern C}
    (s : Lays L R F h k l r P') (t : Lays L R F' h k l r Q') :
    Deform (box L R h k l r) P' Q' := by
  have x := (u.low.widen i.le j.le)
  have y := (v.high.widen i.le j.le)
  have a := w.widen (box_widen u.low.inside u.high.inside i.le j.le)
  have b := ((s.low.safe x).draw m).refl.merge a (box_stack m u.height x.order.matches)
  exact (around i j m n u s).trans ((b.pad ((y.safe t.high).draw n)
    (box_stack (m.trans u.height) n y.order.matches)).trans (around i j m n v t).symm)

theorem Relates.symm (e : Relates F F') : Relates F' F := by
  obtain ⟨_,_,_,_,_,_,_,_,h,x,y,p⟩ := e
  exact ⟨_,_,_,_,_,_,_,_,h,y,x,p.symm⟩

theorem Relates.of_layout (u : L < R) (x : Lays L R F h k l r P)
    (y : Lays L R F' h k l r P) : Relates F F' :=
  ⟨_,_,_,_,_,_,_,_,u,x,y,x.draw.refl⟩

theorem Relates.trans (x : Relates F F') (y : Relates F' F'') : Relates F F'' := by
  obtain ⟨x₀,x₁,s,t,_,_,_,_,u,a,b,c⟩ := x
  obtain ⟨y₀,y₁,p,q,_,_,_,_,_,e,d,i⟩ := y
  obtain ⟨L,z⟩ := exists_lt (min x₀ y₀)
  obtain ⟨R,z'⟩ := exists_gt (max x₁ y₁)
  obtain ⟨h,w⟩ := exists_lt (min s p)
  obtain ⟨k,w'⟩ := exists_gt (max t q)
  obtain ⟨j,j'⟩ := lt_min_iff.mp z
  obtain ⟨l,l'⟩ := max_lt_iff.mp z'
  obtain ⟨r,r'⟩ := lt_min_iff.mp w
  obtain ⟨m,m'⟩ := max_lt_iff.mp w'
  have width := (j.trans u).trans l
  have height := (r.trans a.height).trans m
  have low := a.low.widen j.le l.le
  have high := a.high.widen j.le l.le
  obtain ⟨_,f⟩ := layout width height F low high
  obtain ⟨_,g⟩ := layout width height F' low high
  obtain ⟨_,k⟩ := layout width height F'' low high
  exact ⟨_,_,_,_,_,_,_,_,width,f,k,(enlarge j l r m a b c f g).trans
    (enlarge j' l' r' m' e d i g k)⟩

theorem Relates.pre (x : Relates G G') (F : Raw C a b) :
    Relates (F ≫ₚ G) (F ≫ₚ G') := by
  obtain ⟨L,R,h,k,l,r,_,_,w,p,q,m⟩ := x
  obtain ⟨h',u⟩ := exists_lt h
  obtain ⟨_,z⟩ := place w a
  obtain ⟨_,f⟩ := layout w u F z p.low
  exact ⟨_,_,_,_,_,_,_,_,w,.seq f p,.seq f q,
    f.draw.refl.merge m (box_stack u p.height p.low.order.matches)⟩

theorem Relates.post (x : Relates F F') (G : Raw C b c) :
    Relates (F ≫ₚ G) (F' ≫ₚ G) := by
  obtain ⟨L,R,h,k,l,r,_,_,w,p,q,m⟩ := x
  obtain ⟨k',u⟩ := exists_gt k
  obtain ⟨_,z⟩ := place w c
  obtain ⟨_,f⟩ := layout w u G p.high z
  exact ⟨_,_,_,_,_,_,_,_,w,.seq p f,.seq q f,m.pad f.draw (box_stack p.height u p.high.order.matches)⟩

theorem Relates.seq (x : Relates F F') (y : Relates G G') :
    Relates (F ≫ₚ G) (F' ≫ₚ G') := (x.post G).trans (y.pre F')

theorem somewhere (F : Raw C a b) :
    ∃ l r P, Lays 0 1 F 0 1 l r P := by
  obtain ⟨l,p⟩ := place (L:=0) (R:=1) zero_lt_one a
  obtain ⟨r,q⟩ := place (L:=0) (R:=1) zero_lt_one b
  exact ⟨l,r,layout zero_lt_one zero_lt_one F p q⟩

theorem Relates.refl (F : Raw C a b) : Relates F F := by
  obtain ⟨_,_,_,p⟩ := somewhere F
  exact .of_layout zero_lt_one p p

end LeanK6.Divisibility.Bands
end

