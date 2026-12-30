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

public import LeanK6.LinkInvariants.HeightIntervals.Glide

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

def Outside (σ : Equiv.Perm V) (y : V → ℝ) (v : V) (t : ℝ) : Prop :=
  (t < y v ∧ t < y (σ v)) ∨ (y v < t ∧ y (σ v) < t)

structure Paired (σ : Equiv.Perm V) (v : V) (x y z X Y Z : V → ℝ) : Prop where
  short : NoShort σ
  first : Regular x y
  second : Regular X Y
  swap : Y = exchange σ v y
  line : ∀ i, i ≠ v → ∀ t, edgeAt σ x y i t = edgeAt σ X Y i t
  slope : ∀ i, i ≠ v → edgeSlope σ x y i = edgeSlope σ X Y i
  depth : ∀ i, i ≠ v → ∀ t, edgeAt σ z y i t = edgeAt σ Z Y i t

namespace Paired

theorem of_glide (s : NoShort σ) (r : Regular x y)
    (r' : Regular (glide σ v x y) (exchange σ v y)) (z : V → ℝ) :
    Paired σ v x y z (glide σ v x y) (exchange σ v y) (glide σ v z y) :=
  ⟨s,r,r',rfl,
   fun i h t => (glide_line h (r.inj.ne (s.step i)) (r'.inj.ne (s.step i)) x t).symm,
   fun i h => (glide_slope h (r.inj.ne (s.step i)) (r'.inj.ne (s.step i))).symm,
   fun i h t => (glide_line h (r.inj.ne (s.step i)) (r'.inj.ne (s.step i)) z t).symm⟩

variable (p : Paired σ v x y z X Y Z) (o : Outside σ y v t)
include p

theorem symm : Paired σ v X Y Z x y z :=
  ⟨p.short,p.second,p.first,by rw [p.swap,exchange_twice],
   fun i a t => (p.line _ a _).symm,fun i a => (p.slope _ a).symm,fun i a t => (p.depth _ a _).symm⟩

include o

theorem outside : Outside σ Y v t := by
  rw [p.swap,Outside,exchange_start,exchange_end]
  exact o.imp And.symm And.symm

theorem less (i : V) : y i < t ↔ Y i < t := by
  rw [p.swap]
  by_cases e : i = v
  · rw [e,exchange_start]
    rcases o with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> intro h <;> linarith
  by_cases g : i = σ v
  · rw [g,exchange_end]
    rcases o with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> intro h <;> linarith
  rw [exchange_other _ _ _ e g]

theorem more (i : V) : t < y i ↔ t < Y i := by
  rw [p.swap]
  by_cases e : i = v
  · rw [e,exchange_start]
    rcases o with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> intro h <;> linarith
  by_cases g : i = σ v
  · rw [g,exchange_end]
    rcases o with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> intro h <;> linarith
  rw [exchange_other _ _ _ e g]

theorem equal (e : y i = t) : Y i = t := by
  rcases lt_trichotomy (Y i) t with h|h|h
  · exact (((p.less o i).mpr h).ne e).elim
  · exact h
  exact (((p.more o i).mpr h).ne' e).elim

theorem below (b : Below σ y i t) : Below σ Y i t :=
  b.imp (p.less o _).mp (p.less o _).mp

theorem above (b : Above σ y i t) : Above σ Y i t :=
  b.imp (p.more o _).mp (p.more o _).mp

theorem active (i : V) : Active σ y i t ↔ Active σ Y i t := by
  unfold Active
  rw [p.less o,p.more o,p.less o,p.more o]

omit p in
theorem no_active (a : Active σ y i t) : i ≠ v := by
  rintro rfl
  rcases o with ⟨a₁,b⟩|⟨a₁,b⟩ <;> rcases a with ⟨c,d⟩|⟨c,d⟩ <;> linarith

omit p in
theorem no_incident (e : y k = t) (a : Incident σ k i j) : i ≠ v := by
  rintro rfl
  rcases a.first with rfl|rfl <;> rcases o with ⟨c,d⟩|⟨c,d⟩ <;> linarith

theorem hit (a : Hit σ x y i j t) : Hit σ X Y i j t := by
  refine ⟨a.ne,(p.active o _).mp a.first,(p.active o _).mp a.second,?_⟩
  rw [← p.line i (no_active o a.first),← p.line j (no_active o a.second),a.equal]

theorem move {m : Move V} (a : AtMove σ x y z t m) :
    AtMove σ X Y Z t m ∧ v ∉ m.src ∧ v ∉ m.tgt := by
  cases a with
  | birth k i j e h a b u =>
    have l := no_incident o e h
    have r := no_incident o e h.symm
    rw [p.slope _ l,p.slope _ r] at u
    exact ⟨.birth _ _ _ (p.equal o e) h (p.above o a) (p.above o b) u,by simp [Move.src],
      by simp [Move.tgt,l.symm,r.symm]⟩
  | death k i j e h a b u =>
    have l := no_incident o e h
    have r := no_incident o e h.symm
    rw [p.slope _ l,p.slope _ r] at u
    exact ⟨.death _ _ _ (p.equal o e) h (p.below o a) (p.below o b) u,
      by simp [Move.src,l.symm,r.symm],by simp [Move.tgt]⟩
  | pass k i j e h a b =>
    exact ⟨.pass _ _ _ (p.equal o e) h (p.below o a) (p.above o b),
      by simp [Move.src,(no_incident o e h).symm],by simp [Move.tgt,(no_incident o e h.symm).symm]⟩
  | cross i j over h u e =>
    have l := no_active o h.first
    have r := no_active o h.second
    rw [p.slope _ l,p.slope _ r] at u
    rw [p.depth _ l,p.depth _ r] at e
    exact ⟨.cross _ _ _ (p.hit o h) u e,by simp [Move.src,l.symm,r.symm],by simp [Move.tgt,l.symm,r.symm]⟩

end Paired


namespace Paired

variable (p : Paired σ v x y z X Y Z) (o : Outside σ y v t)

include p o in
theorem left {a : List V} (m : ∀ i ∈ a, Active σ y i t) (r : a.Pairwise (LeftOf σ x y t)) :
    a.Pairwise (LeftOf σ X Y t) := by
  apply r.imp_of_mem
  intro i j hi hj
  unfold LeftOf
  rw [p.line i (no_active o (m i hi)),p.line j (no_active o (m j hj))]
  exact id

include p in
theorem valid [Finite V] {e : Event V} (h : Outside σ y v e.height) (a : Valid σ x y z e) :
    Valid σ X Y Z e ∧ v ∉ e.src ∧ v ∉ e.tgt := by
  have w := a.window p.first p.short
  obtain ⟨u,l,r⟩ := p.move h a.action
  have k : e.move.anchor ≠ v := by
    intro b
    rcases e.move.anchor_mem with m|m
    · exact l (b ▸ m)
    exact r (b ▸ m)
  have t := u.centered p.second p.short
  have W : Window σ X Y e.height (edgeAt σ X Y e.move.anchor e.height) e.left e.right := by
    refine ⟨t.core,?_,?_,p.left h (fun i a => ((w.memL i).mp a).1) w.ordL,
      p.left h (fun i a => ((w.memR i).mp a).1) w.ordR⟩
    · intro i
      rw [w.memL,← p.active h,← p.line _ k]
      apply and_congr_right
      intro g
      rw [p.line i (no_active h g)]
    intro i
    rw [w.memR,← p.active h,← p.line _ k]
    apply and_congr_right
    intro g
    rw [p.line i (no_active h g)]
  have g : v ∉ e.left := fun b => no_active h ((w.memL _).mp b).1 rfl
  have d : v ∉ e.right := fun b => no_active h ((w.memR _).mp b).1 rfl
  exact ⟨W.valid u t,by simp [Event.src,g,l,d],by simp [Event.tgt,g,r,d]⟩

include p in
theorem common [Finite V] {es fs : List (Event V)}
    (a : Trace σ x y z es) (b : Trace σ X Y Z fs)
    (P : ℝ → Prop) (h : ∀ t, P t → Outside σ y v t) :
    es.filter (fun e => decide (P e.height)) = fs.filter (fun e => decide (P e.height)) := by
  have f (es : List (Event V)) (t : es.Pairwise (fun i j => i.height < j.height)) :=
    t.filter (fun e => decide (P e.height))
  apply List.Perm.eq_of_pairwise _ (f es a.increasing) (f fs b.increasing)
  · apply (List.perm_ext_iff_of_nodup (a.nodup.filter _) (b.nodup.filter _)).mpr
    intro e
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ⟨m,g⟩ => ⟨b.mem_of_valid p.second p.short
      (p.valid (h _ g) (a.sound _ m)).1,g⟩,fun ⟨m,g⟩ => ⟨a.mem_of_valid p.first p.short
      (p.symm.valid (p.outside (h _ g)) (b.sound _ m)).1,g⟩⟩
  exact fun _ _ _ _ ab ba => (lt_asymm ab ba).elim

end Paired

end LeanK6.Divisibility.Slabs
end

