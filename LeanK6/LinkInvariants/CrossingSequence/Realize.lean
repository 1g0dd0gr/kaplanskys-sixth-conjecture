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

public import LeanK6.LinkInvariants.CrossingSequence.Schedule

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SweepRead
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function Annulus Annulus.Leg Radial Spatial LinkPosition
open scoped Classical
variable {m n : ℕ} [NeZero n] {g : Equiv.Perm (Fin m)} {b : SpatialBraid.Travel g} {i j : Fin m}
    {s t u r a d ε x y z : ℝ} {C : Type*} {D : Type}
    {es : List (SpatialBraid.Event m)} {e : SpatialBraid.Event m} {A B : Leg m}
    {P : Leg m → ℝ → E3} {v : C → Fin n → E3}
    {p q w : Vertex C n} {Y : SpatialBraid.Event m → ℝ}

open Tokens

variable {κ : Fin m → D} {c : C → D} {X : ℝ × Token D} {R : Event (Vertex C n)}
    {ls : List (Event (Vertex C n))}

theorem scheduled (u : Anchors P v c κ) (h : Profile P b es Y) (x : X ∈ schedule P es Y κ) :
    (∃ p, yCoord v p = X.1 ∧ (Valley v p ∨ Peak v p)) ∨
    (∃ i j, Hit (cycle C n) (xCoord v) (yCoord v) i j X.1) := by
  rcases schedule_mem.mp x with (⟨i,rfl⟩|⟨e,he,rfl⟩)|⟨i,rfl⟩
  · obtain ⟨p,f,g,_⟩ := u.lower i
    exact .inl ⟨p,by simp only [f,node_y],.inl g⟩
  · have d : rise e.left ≠ rise e.right := fun e' =>
      (h.transcript.checked _ he).different (Leg.rise.inj e')
    obtain ⟨p,q,_,_,hit⟩ := meet_hit u.fit h.rising d (h.marked _ he).switch.toMeet
    exact .inr ⟨p,q,hit⟩
  · obtain ⟨p,f,g⟩ := u.upper i
    exact .inl ⟨p,by simp only [f,node_y],.inr g⟩

theorem not_pass (u : Anchors P v c κ) (h : Profile P b es Y) (x : X ∈ schedule P es Y κ)
    (a : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) R)
    (y : R.height = X.1) (hm : R.move = .pass w p q) : False := by
  have g := a.action
  rw [hm,y] at g
  cases g with
  | pass _ _ _ yt inc lo hi =>
    rcases scheduled u h x with ⟨p,hp,e⟩|⟨_,_,z⟩
    · have eq := u.fit.polygon.regular.inj (hp.trans yt.symm)
      subst p
      rw [← yt] at lo hi
      exact e.elim (fun t => end_not_both inc.first (t.side inc) lo)
        (fun t => end_not_both inc.second hi (t.side inc.symm))
    exact z.not_vertex u.fit.polygon.regular u.fit.polygon.short _ yt.symm

theorem realized (u : Anchors P v c κ) (h : Profile P b es Y)
    (T : Trace (cycle C n) (xCoord v) (yCoord v) (zCoord v) ls)
    (x : X ∈ schedule P es Y κ) :
    ∃ R ∈ ls, R.height = X.1 ∧ ∃ B, stamp v c R = some B := by
  have k : Critical (cycle C n) (xCoord v) (yCoord v) X.1 :=
    (scheduled u h x).imp_left fun ⟨p,f,_⟩ => ⟨p,f⟩
  obtain ⟨R,d,z⟩ := (T.complete _).mp k
  refine ⟨R,d,z,?_⟩
  cases hm : R.move with
  | pass _ _ _ => exact (not_pass u h x (T.sound R d) z hm).elim
  | _ => simp [stamp,record,hm,Tokens.mark]

theorem height_injective {L : List (ℝ × Token D)} (t : L.Pairwise (fun x y => x.1 < y.1)) :
    InjOn Prod.fst {a | a ∈ L} := by
  let R (a b : ℝ × Token D) := a.1 ≠ b.1
  have : Std.Symm R := ⟨fun _ _ f => Ne.symm f⟩
  have p : L.Pairwise R := t.imp fun f => f.ne
  intro a ha b hb e
  by_contra ne
  exact p.forall ha hb ne e

theorem stamp_eq [Finite C] (u : Anchors P v c κ) (h : Profile P b es Y)
    (T : Trace (cycle C n) (xCoord v) (yCoord v) (zCoord v) ls) :
    ls.filterMap (stamp v c) = schedule P es Y κ := by
  have t := stamp_sorted T c
  have s := schedule_sorted h κ
  have nd (l : List (ℝ × Token D)) (a : l.Pairwise (fun x y => x.1 < y.1)) :
      l.Nodup := a.imp (by rintro x _ w rfl; exact lt_irrefl _ w)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ f g => (lt_asymm f g).elim) t s
    ((List.perm_ext_iff_of_nodup (nd _ t) (nd _ s)).mpr ?_)
  intro X
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨R,d,f⟩
    exact stamp_sound u h (T.sound _ d) f
  intro x
  obtain ⟨R,d,eq,B,sb⟩ := realized u h T x
  have g := height_injective s (x₁ := B) (x₂ := X) (stamp_sound u h (T.sound _ d) sb) x
    ((stamp_height sb).symm.trans eq)
  exact ⟨R,d,g ▸ sb⟩

end LeanK6.Divisibility.SweepRead
end

