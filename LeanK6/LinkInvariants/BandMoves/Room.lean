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

public import LeanK6.LinkInvariants.BandMoves.Margin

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

theorem Seam.widen (v : Seam L R c e d f g) (h : x ≤ L) (k : R ≤ y) : Seam x y c e d f g := by
  obtain ⟨w,s,t,l,r,a,b,p,q,rfl,rfl⟩ := v
  exact ⟨w,s,t,l,r,⟨h.trans_lt a.1,a.2.trans_le k⟩,b,p.widen h le_rfl,q.widen le_rfl k,rfl,rfl⟩

theorem Lays.widen (u : Lays L R F h k l r P) (i : x ≤ L) (j : R ≤ y) :
    Lays x y F h k l r P := by
  induction F generalizing h k l r P with
  | idle =>
    rw [Lays] at u
    obtain ⟨t,p,q,rfl⟩ := u
    exact .idle t (p.widen i j) (q.widen i j)
  | play =>
    rw [Lays] at u
    obtain ⟨p,q,_,_,_,t,v,rfl⟩ := u
    exact .play (p.widen i j) (q.widen i j) t (v.widen i j)
  | seq _ _ ih ik =>
    rw [Lays] at u
    obtain ⟨_,_,_,_,p,q,rfl⟩ := u
    exact .seq (ih p) (ik q)

theorem vacant_gate (a : inbox (spot p) l = []) (b : inbox (spot p) r = []) :
    Port.Fills .blank (box L R h k l r p) := by
  unfold box
  simp only [a,b,gate]
  split_ifs <;> first | exact .same _ | exact .enlarge

theorem box_widen (a : Within L R l) (b : Within L R r) (i : x ≤ L) (j : R ≤ y) :
    Fills (box L R h k l r) (box x y h k l r) := by
  intro p
  by_cases g : p 0 ∈ Ioo L R
  · have w : p 0 ∈ Ioo x y := ⟨i.trans_lt g.1,g.2.trans_le j⟩
    simp only [box,ite_eq_left g,ite_eq_left w]
    exact .same _
  have e : box L R h k l r p = .blank := by simp [box,g]
  rw [e]
  exact vacant_gate (a.vacant g) (b.vacant g)

theorem box_join (a : Within L m l) (b : Within L m r) (c : Within m R f)
    (d : Within m R g) (e : m ∈ Ioo L R) :
    Fits (box L m h k l r) (box m R h k f g) (box L R h k (l ++ f) (r ++ g)) := by
  intro p
  by_cases v : p 0 ∈ Ioo L m
  · have out : p 0 ∉ Ioo m R := fun y => v.2.not_ge y.1.le
    have inside : p 0 ∈ Ioo L R := ⟨v.1,v.2.trans e.2⟩
    simp only [box,ite_eq_left v,ite_eq_right out,ite_eq_left inside,inbox_append,
      c.vacant (u:=spot p) out,d.vacant (u:=spot p) out,List.append_nil]
    exact .left (.same _)
  by_cases w : p 0 ∈ Ioo m R
  · have inside : p 0 ∈ Ioo L R := ⟨e.1.trans w.1,w.2⟩
    simp only [box,ite_eq_right v,ite_eq_left w,ite_eq_left inside,inbox_append,
      a.vacant (u:=spot p) v,b.vacant (u:=spot p) v,List.nil_append]
    exact .right (.same _)
  have i : box L m h k l r p = .blank := by simp [box,v]
  have j : box m R h k f g p = .blank := by simp [box,w]
  rw [i,j]
  apply Port.Fits.left
  apply vacant_gate
  · rw [inbox_append,a.vacant v,c.vacant w];rfl
  rw [inbox_append,b.vacant v,d.vacant w];rfl

theorem box_closed (L R h k : ℝ) : Fills (box L R h k ([] : Lineup C) []) (fun _ => .free) := by
  intro p
  simp only [box,inbox,gate]
  split_ifs <;> first | exact .same _ | exact .enlarge

end LeanK6.Divisibility.Bands
end

