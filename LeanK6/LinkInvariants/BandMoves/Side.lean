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

public import LeanK6.LinkInvariants.BandMoves.Witness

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

theorem vertical_cut (l : Lineup C) (u : h < m) (v : m < k) :
    wires h k l l = wires h m l l ⊔ wires m k l l := by
  have a := sub_pos.mpr (u.trans v)
  have b : (m-h)/(k-h) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr u) a,(div_lt_one a).mpr (sub_lt_sub_right v h)⟩
  have c : blend h k ((m-h)/(k-h)) = m := by
    rw [blend_real];field_simp;ring
  simpa only [c,mix_self] using (divide_wires (l:=l) rfl h k b)

theorem Seam.left {w : Row C} (p : Seam L R c e d f g) (a : Placed x L w l)
    (u : x < L) : Seam x R (w*c) e d (l ++ f) (l ++ g) := by
  obtain ⟨s,y,z,b,t,h,v,p,q,rfl,rfl⟩ := p
  refine ⟨s,y,z,l ++ b,t,⟨u.trans h.1,h.2⟩,v,a.join p ⟨u,h.1⟩,q,?_,?_⟩ <;> simp

theorem Seam.right {w : Row C} (p : Seam L R c e d f g) (a : Placed R x w r)
    (u : R < x) : Seam L x c e (d*w) (f ++ r) (g ++ r) := by
  obtain ⟨s,y,z,b,t,h,v,p,q,rfl,rfl⟩ := p
  refine ⟨s,y,z,b,t ++ r,⟨h.1,h.2.trans u⟩,v,p,q.join a ⟨h.2,u⟩,?_,?_⟩ <;> simp

theorem Lays.left (v : Lays L R F h k l r P) (s : Placed x L c f) (a : x < L) (b : L < R) :
    Lays x R (pad c 1 F) h k (f ++ l) (f ++ r) (wires h k f f ⊔ P) := by
  induction F generalizing h k l r P with
  | idle =>
    rw [Lays] at v
    obtain ⟨t,p,q,rfl⟩ := v
    have w := Lays.idle t (s.join p ⟨a,b⟩) (s.join q ⟨a,b⟩)
    rw [wires_append _ _ rfl] at w
    exact w
  | play l₀ e₀ r₀ =>
    rw [Lays] at v
    obtain ⟨p,q,_,_,_,t,w,rfl⟩ := v
    have z := Lays.play (s.join p ⟨a,b⟩) (s.join q ⟨a,b⟩) t (w.left s a)
    rw [wires_append _ _ rfl,wires_append _ _ rfl] at z
    rw [vertical_cut f t.1 t.2]
    simpa only [sup_assoc,sup_left_comm,sup_comm] using! z
  | seq _ _ ih ik =>
    rw [Lays] at v
    obtain ⟨_,_,_,_,p,q,rfl⟩ := v
    rw [vertical_cut f p.height q.height]
    simpa only [pad,sup_assoc,sup_left_comm,sup_comm] using (ih p).seq (ik q)

theorem Lays.right (v : Lays L R F h k l r P) (s : Placed R x c f) (a : L < R) (b : R < x) :
    Lays L x (pad 1 c F) h k (l ++ f) (r ++ f) (P ⊔ wires h k f f) := by
  induction F generalizing h k l r P with
  | idle =>
    rw [Lays] at v
    obtain ⟨t,p,q,rfl⟩ := v
    have w := Lays.idle t (p.join s ⟨a,b⟩) (q.join s ⟨a,b⟩)
    rw [wires_append _ _ (p.colors.trans q.colors.symm)] at w
    exact w
  | play l₀ e₀ r₀ =>
    rw [Lays] at v
    obtain ⟨p,q,_,_,_,t,w,rfl⟩ := v
    have z := Lays.play (c:=l₀) (d:=r₀*c) (e:=e₀) (p.join s ⟨a,b⟩) (q.join s ⟨a,b⟩) t (w.right s b)
    rw [wires_append _ _ (p.colors.trans w.colors.1.symm),
      wires_append _ _ (w.colors.2.trans q.colors.symm)] at z
    rw [vertical_cut f t.1 t.2]
    simpa only [sup_assoc,sup_left_comm,sup_comm] using! z
  | seq _ _ ih ik =>
    rw [Lays] at v
    obtain ⟨_,_,_,_,p,q,rfl⟩ := v
    rw [vertical_cut f p.height q.height]
    simpa only [pad,sup_assoc,sup_left_comm,sup_comm] using (ih p).seq (ik q)

theorem Relates.pad {F' : Raw C a b} (v : Relates F F') (c d : Row C) :
    Relates (Movies.pad c d F) (Movies.pad c d F') := by
  obtain ⟨L,R,h,k,l,r,P,Q,t,p,q,w⟩ := v
  obtain ⟨x,i⟩ := exists_lt L
  obtain ⟨y,j⟩ := exists_gt R
  obtain ⟨f,u⟩ := place i c
  obtain ⟨g,z⟩ := place j d
  have a := p.left u i t
  have b := q.left u i t
  have s := ((u.safe u).draw p.height).refl.merge w
    (box_join u.inside u.inside p.low.inside p.high.inside ⟨i,t⟩)
  have A := a.right z (i.trans t) j
  have B := b.right z (i.trans t) j
  rw [pad_pad] at A B
  exact ⟨_,_,_,_,_,_,_,_,(i.trans t).trans j,A,B,s.pad ((z.safe z).draw p.height)
    (box_join a.low.inside a.high.inside z.inside z.inside ⟨i.trans t,j⟩)⟩

end LeanK6.Divisibility.Bands
end

