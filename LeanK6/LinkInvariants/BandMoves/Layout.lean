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

public import LeanK6.LinkInvariants.BandMoves.Seam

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

def Lays (L R : ℝ) :
    {a b : Row C} → Raw C a b → ℝ → ℝ → Lineup C → Lineup C → Pattern C → Prop
  | _,_,.idle a,h,k,l,r,P =>
    h < k ∧ Placed L R a l ∧ Placed L R a r ∧ P = wires h k l r
  | _,_,@Raw.play _ a b c i d,h,k,l,r,P =>
    Placed L R (c*a*d) l ∧ Placed L R (c*b*d) r ∧
    ∃ m f g, m ∈ Ioo h k ∧ Seam L R c i d f g ∧ P = wires h m l f ⊔ wires m k g r
  | _,_,.seq F G,h,k,l,r,P =>
    ∃ m t Q T, Lays L R F h m l t Q ∧ Lays L R G m k t r T ∧ P = Q ⊔ T

theorem Lays.idle (e : h < k) (p : Placed L R a l) (q : Placed L R a r) :
    Lays L R (.idle a) h k l r (wires h k l r) := by
  rw [Lays]
  exact ⟨e,p,q,rfl⟩

theorem Lays.play (p : Placed L R (c*a*d) l) (q : Placed L R (c*b*d) r)
    (t : m ∈ Ioo h k) (u : Seam L R c e d f g) :
    Lays L R (.play c e d) h k l r (wires h m l f ⊔ wires m k g r) := by
  rw [Lays]
  exact ⟨p,q,m,f,g,t,u,rfl⟩

theorem Lays.seq (u : Lays L R F h m l f P) (v : Lays L R G m k f r Q) :
    Lays L R (F ≫ₚ G) h k l r (P ⊔ Q) := by
  rw [Lays]
  exact ⟨m,f,P,Q,u,v,rfl⟩

theorem Lays.valid (u : Lays L R F h k l r P) :
    h < k ∧ Placed L R a l ∧ Placed L R b r := by
  induction F generalizing h k l r P with
  | idle => rw [Lays] at u; exact ⟨u.1,u.2.1,u.2.2.1⟩
  | play =>
    rw [Lays] at u
    obtain ⟨p,q,_,_,_,w,_⟩ := u
    exact ⟨w.1.trans w.2,p,q⟩
  | seq _ _ ih ik =>
    rw [Lays] at u
    obtain ⟨_,_,_,_,p,q,_⟩ := u
    exact ⟨(ih p).1.trans (ik q).1,(ih p).2.1,(ik q).2.2⟩

theorem Lays.height (u : Lays L R F h k l r P) : h < k := u.valid.1

theorem Lays.low (u : Lays L R F h k l r P) : Placed L R a l := u.valid.2.1

theorem Lays.high (u : Lays L R F h k l r P) : Placed L R b r := u.valid.2.2

theorem Lays.draw (u : Lays L R F h k l r P) : Draws (box L R h k l r) P := by
  induction F generalizing h k l r P with
  | idle =>
    rw [Lays] at u
    obtain ⟨t,p,q,rfl⟩ := u
    exact (p.safe q).draw t
  | play =>
    rw [Lays] at u
    obtain ⟨p,q,_,_,_,t,v,rfl⟩ := u
    obtain ⟨j,k⟩ := v.safe p q
    exact (j.draw t.1).merge (k.draw t.2) (box_stack t.1 t.2 v.mates)
  | seq _ _ ih ik =>
    rw [Lays] at u
    obtain ⟨_,_,_,_,p,q,rfl⟩ := u
    exact (ih p).merge (ik q) (box_stack p.height q.height p.high.order.matches)

theorem layout (t : L < R) (z : h < k) (F : Raw C a b) (u : Placed L R a l)
    (v : Placed L R b r) : ∃ P, Lays L R F h k l r P := by
  induction F generalizing h k l r with
  | idle => exact ⟨_,.idle z u v⟩
  | play c e d =>
    obtain ⟨m,j,i⟩ := exists_between z
    obtain ⟨_,_,w⟩ := Seam.exists_for t c e d
    exact ⟨_,.play u v (show m ∈ Ioo h k from ⟨j,i⟩) w⟩
  | @seq a b c F G ih ik =>
    obtain ⟨m,j,i⟩ := exists_between z
    obtain ⟨_,w⟩ := place t b
    obtain ⟨_,p⟩ := ih j u w
    obtain ⟨_,q⟩ := ik i w v
    exact ⟨_,.seq p q⟩

end LeanK6.Divisibility.Bands
end

