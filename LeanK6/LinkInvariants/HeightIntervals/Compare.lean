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

public import LeanK6.LinkInvariants.HeightIntervals.Bends

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

variable {m : Move V} {e : Event V} {gs hs : List (Event V)} {U W : Row C} {f : U ⟶ W}

def Parallel (σ : Equiv.Perm V) (y Y : V → ℝ) (color : V → C) (K : V → ℤ)
    (es fs : List (Event V)) : Prop :=
  ∀ ⦃s r s' r' : List V⦄ ⦃p q⦄, Picture σ y color K es s r p → Picture σ Y color K fs s' r' q →
    Matches (translate p) (translate q)

theorem Parallel.stack (h : Parallel σ y Y color K es fs) (g : Parallel σ y Y color K gs hs) :
    Parallel σ y Y color K (es ++ gs) (fs ++ hs) := by
  intro s r s' r' p q a b
  obtain ⟨_,_,_,ha,hb,u⟩ := a.split
  obtain ⟨_,_,_,ha',hb',v⟩ := b.split
  rw [translate_eq u,translate_eq v,Braiding.stack,Braiding.stack]
  exact (h ha ha').stack (g hb hb')

theorem both_act (l : wiresAt σ y color s = wiresAt σ Y color s)
    (k : wiresAt σ y color r = wiresAt σ Y color r)
    (h : Acts σ y color K es (context (wiresAt σ y color s) f (wiresAt σ y color r)))
    (g : Acts σ Y color K fs (context (wiresAt σ Y color s) f (wiresAt σ Y color r))) :
    Parallel σ y Y color K es fs :=
  fun _ _ _ _ _ _ p q => (h p).trans (((Matches.refl f).context l k).trans (g q).symm)

theorem compare_corners {b d : Bool} {c : C} (t u : ℝ)
    (l : wiresAt σ y color s = wiresAt σ Y color s)
    (k : wiresAt σ y color r = wiresAt σ Y color r)
    (h : CornerData σ y color K v i j c b true d)
    (g : CornerData σ Y color K v i j c b false d) :
    Parallel σ y Y color K (forward v i j s r b d t u) (backward v i j s r b d t u) := by
  cases b <;> cases d
  · exact both_act l k (h.bend_up ..) (g.both_down ..)
  · exact both_act l k (h.cup_up ..) (g.cup_down ..)
  · exact both_act l k (h.cap_up ..) (g.cap_down ..)
  exact both_act l k (h.both_up ..) (g.bend_down ..)

theorem agree_wires (color : V → C) (h : ∀ i ∈ s, up σ y i = up σ Y i) :
    wiresAt σ y color s = wiresAt σ Y color s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have g : strandAt σ y color i = strandAt σ Y color i := by
      unfold strandAt
      rw [h i (.head _)]
    exact congrArg₂ (· * ·) g (ih fun j hj => h j (.tail _ hj))

theorem acts_twists {c : C} {o : Bool} (hi : color i = c) (hj : color j = c)
    (ui : up σ y i = o) (uj : up σ y j = !o) :
    Acts σ y color K [bare (.birth v i j)]
      (cup c o ≫ (Turn.power c o (K i) ⊚ Turn.power c (!o) (K j))) := by
  intro s r p a
  obtain ⟨rfl,rfl,_⟩ := on_step a
  exact compare_birth hi hj ui uj a

theorem acts_cross {a b : Row C} {o : Bool} (hi : strandAt σ y color i = a)
    (hj : strandAt σ y color j = b) :
    Acts σ y color K [bare (.cross i j o)] (cross o a b) := by
  subst a b
  intro s r p a
  obtain ⟨_,_,f,h,g⟩ := on_step a
  apply g.trans
  cases h
  · exact .of_eq (positive _ _)
  exact .of_eq (negative _ _)

theorem same_primitive (k : V → ℤ) (h : ∀ i, i ∈ m.src ∨ i ∈ m.tgt → up σ y i = up σ Y i)
    {p q} (a : Primitive σ y color m p) (b : Primitive σ Y color m q) :
    Matches (translate (adjusted (label σ y color) k m p))
      (translate (adjusted (label σ Y color) k m q)) := by
  have g {U W : Row C} {f : U ⟶ W}
      (u : Acts σ y color k [bare m] f) (v : Acts σ Y color k [bare m] f) :=
    (u.primitive a).trans (v.primitive b).symm
  cases a with
  | cup v i j inc hc ho =>
    have I := h i (by simp [Move.tgt])
    have J := h j (by simp [Move.tgt])
    exact g (acts_twists rfl hc.symm rfl ho)
      (acts_twists rfl hc.symm I.symm (J.symm.trans ho))
  | cap v i j =>
    exact g (acts_cap rfl rfl) (acts_cap rfl (h j (by simp [Move.src])).symm)
  | straight v i j =>
    exact g (acts_pass rfl rfl) (acts_pass rfl (h i (by simp [Move.src])).symm)
  | over i j | under i j =>
    have I := h i (by simp [Move.src])
    have J := h j (by simp [Move.src])
    exact g (acts_cross rfl rfl)
      (acts_cross (by unfold strandAt; rw [I]) (by unfold strandAt; rw [J]))


theorem same_event (k : V → ℤ) (color : V → C) (h : ∀ i, i ≠ v → up σ y i = up σ Y i)
    (u : v ∉ e.src ∧ v ∉ e.tgt) : Parallel σ y Y color k [e] [e] := by
  have z : ∀ i, i ∈ e.move.src ∨ i ∈ e.move.tgt → up σ y i = up σ Y i := by
    intro i g
    apply h
    rintro rfl
    exact g.elim (fun m => u.1 (by simp [Event.src,m])) (fun m => u.2 (by simp [Event.tgt,m]))
  have l := agree_wires (s:=e.left) color (fun i hi => h i (by rintro rfl; exact u.1 (by simp [Event.src,hi])))
  have r := agree_wires (s:=e.right) color (fun i hi => h i (by rintro rfl; exact u.1 (by simp [Event.src,hi])))
  intro _ _ _ _ _ _ p q
  cases p with
  | step _ a x =>
    cases q with
    | step _ b y =>
      cases x
      cases y
      rw [Braiding.stack,Braiding.stack,Braiding.wires,Braiding.wires,Category.comp_id,Category.comp_id]
      exact (translate_surround _ _ _).trans (((same_primitive k z a b).context l r).trans
        (translate_surround _ _ _).symm)

theorem same_events (k : V → ℤ) (color : V → C) (h : ∀ i, i ≠ v → up σ y i = up σ Y i)
    (u : Avoids v es) (n : es ≠ []) : Parallel σ y Y color k es es := by
  induction es with
  | nil => exact (n rfl).elim
  | cons e es ih =>
    have a := same_event k color h (u e (.head _))
    by_cases b : es = []
    · subst es
      exact a
    exact a.stack (ih (fun i m => u i (.tail _ m)) b)

theorem Parallel.outward (P : Parallel σ y Y color K es fs)
    (h : ∀ i, i ≠ v → up σ y i = up σ Y i) (u : Avoids v gs) (w : Avoids v hs) :
    Parallel σ y Y color K (gs ++ es ++ hs) (gs ++ fs ++ hs) := by
  have a : Parallel σ y Y color K (gs ++ es) (gs ++ fs) := by
    by_cases n : gs = []
    · rwa [n,List.nil_append,List.nil_append]
    exact (same_events K color h u n).stack P
  by_cases n : hs = []
  · rwa [n,List.append_nil,List.append_nil]
  exact a.stack (same_events K color h w n)

variable {X' Y' Z' : V → ℝ} [Finite V]

theorem pass_wall
    (p : NearLane σ v x y X Y) (q : NearLane σ v x y X' Y')
    (e : Paired σ v X Y Z X' Y' Z') (pos : Y v < Y (σ v))
    (T : Trace σ X Y Z es) (U : Trace σ X' Y' Z' fs)
    (hc : ∀ i, color (σ i) = color i) (kv : K v = 0) (kj : K (σ v) = 0) :
    Parallel σ Y Y' color K es fs := by
  obtain ⟨l,r,w⟩ := p.lane.sides
  obtain ⟨start,finish,u,f,g,g'⟩ := paired_traces w p q e pos T U
  have h (i : V) (a : i ≠ v) := (p.same i a).trans (q.same i a).symm
  have l' := agree_wires (s:=l) color fun i hi => h i (fun b => w.avoids.1 (b ▸ hi))
  have r' := agree_wires (s:=r) color fun i hi => h i (fun b => w.avoids.2 (b ▸ hi))
  have s := e.short
  have ci : color (σ.symm v) = color v := by simpa using (hc (σ.symm v)).symm
  have d : up σ Y' v = false := decide_eq_false (by rw [e.swap,exchange_start,exchange_end]; exact pos.not_gt)
  rw [g,g']
  apply Parallel.outward _ h u f
  exact compare_corners _ _ l' r'
    ⟨ci,rfl,hc v,p.same _ (s.pred _),decide_eq_true pos,p.same _ (s.step _).symm,kv,kj⟩
    ⟨ci,rfl,hc v,q.same _ (s.pred _),d,q.same _ (s.step _).symm,kv,kj⟩

end LeanK6.Divisibility.Slabs
end

