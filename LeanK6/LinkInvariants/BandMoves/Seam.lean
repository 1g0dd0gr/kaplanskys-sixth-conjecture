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

public import LeanK6.LinkInvariants.BandMoves.Center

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

def Seam (L R : ℝ) (c : Row C) (e : Step C a b) (d : Row C) (f g : Lineup C) :=
  ∃ (x y z : ℝ) (l r : Lineup C), x ∈ Ioo L R ∧ Depth e y z ∧
    Placed L x c l ∧ Placed x R d r ∧
    f = l ++ entering e x y z ++ r ∧ g = l ++ leaving e x y z ++ r

variable {e : Step C a b}

theorem Seam.exists_for (t : L < R) (c : Row C) (e : Step C a b) (d : Row C) :
    ∃ f g, Seam L R c e d f g := by
  obtain ⟨x,u,v⟩ := exists_between t
  obtain ⟨l,p⟩ := place u c
  obtain ⟨r,q⟩ := place v d
  obtain ⟨y,z,w⟩ := Depth.exists_for e
  exact ⟨_,_,x,y,z,l,r,⟨u,v⟩,w,p,q,rfl,rfl⟩

theorem Seam.colors (u : Seam L R c e d f g) :
    tags f = cells (c*a*d) ∧ tags g = cells (c*b*d) := by
  obtain ⟨_,_,_,_,_,_,_,p,q,rfl,rfl⟩ := u
  simp [p.colors,q.colors]

theorem Seam.move (v : Seam L R c e d f g) (u : Seam L R c e d l r)
    (b : s ∈ Icc (0:ℝ) 1) : Seam L R c e d (mix s f l) (mix s g r) := by
  obtain ⟨x,y,z,l,r,w,i,p,q,rfl,rfl⟩ := v
  obtain ⟨x',y',z',l',r',w',j,p',q',rfl,rfl⟩ := u
  have k := p.move p' b
  have m := q.move q' b
  rw [blend_self] at k m
  have t := p.colors.trans p'.colors.symm
  have in' : tags (entering e x y z) = tags (entering e x' y' z') := by simp
  have out' : tags (leaving e x y z) = tags (leaving e x' y' z') := by simp
  refine ⟨_,_,_,_,_,blend_in w w' b,i.move j b,k,m,?_,?_⟩
  · rw [List.append_assoc,List.append_assoc,mix_append t,mix_append in',mix_entering,
      List.append_assoc]
  rw [List.append_assoc,List.append_assoc,mix_append t,mix_append out',mix_leaving,
    List.append_assoc]

theorem Mates.surround (u : Mates f g) (i : AtX x f) (j : AtX x g)
    (p : Placed L x a l) (q : Placed x R b r) :
    Mates (l ++ f ++ r) (l ++ g ++ r) := by
  have w : AtX x (f ++ g) := fun t h => (List.mem_append.mp h).elim (i t) (j t)
  have y := p.order.matches.append u (by
    intro v hv t ht h
    exact (p.inside _ (List.mem_append.mp hv |>.elim id id)).2.ne
      ((congrArg Prod.fst h).trans (w _ ht)))
  refine y.append q.order.matches ?_
  intro v hv t ht h
  have e : v ∈ l ∨ v ∈ f ++ g := by
    simp only [List.mem_append] at hv ⊢
    tauto
  have k : v.2.1 ≤ x := e.elim (fun a => (p.inside _ a).2.le) (fun a => (w _ a).le)
  exact (k.trans_lt (q.inside _ ((List.mem_append.mp ht).elim id id)).1).ne (congrArg Prod.fst h)

theorem Seam.mates (v : Seam L R c e d f g) : Mates f g := by
  obtain ⟨x,y,z,_,_,_,i,p,q,rfl,rfl⟩ := v
  exact (i.mates x).surround (entering_x e x y z) (leaving_x e x y z) p q

theorem Seam.usable (v : Seam L R c e d f g) :
    (Gentle f ∧ Within L R f) ∧ (Gentle g ∧ Within L R g) := by
  obtain ⟨x,y,z,l,r,w,_,p,q,rfl,rfl⟩ := v
  have j {l' : Lineup C} (a : AtX x l') :
      Gentle (l ++ l' ++ r) ∧ Within L R (l ++ l' ++ r) :=
    ⟨a.between p q,((p.inside.widen le_rfl w.2.le).join (a.inside w)).join
      (q.inside.widen w.1.le le_rfl)⟩
  exact ⟨j (entering_x e x y z),j (leaving_x e x y z)⟩

theorem Seam.safe (v : Seam L R c e d f g) (p : Placed L R (c*a*d) l)
    (q : Placed L R (c*b*d) r) : Safe L R l f ∧ Safe L R g r := by
  obtain ⟨⟨m,n⟩,j,k⟩ := v.usable
  have i := p.colors.trans v.colors.1.symm
  have h := v.colors.2.trans q.colors.symm
  exact ⟨⟨i,p.inside,n,p.order.ready,v.mates.ready.1,
      scatter_between i (.inl ⟨p.order,m⟩)⟩,
    ⟨h,k,q.inside,v.mates.ready.2,q.order.ready,scatter_between h (.inr ⟨j,q.order⟩)⟩⟩

end LeanK6.Divisibility.Bands
end

