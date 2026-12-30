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
public import LeanK6.LinkInvariants.GeneralPosition.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

def Runs (s : List V) : List (Event V) → List V → Prop
  | [], t => s = t
  | e :: es, t => s = e.src ∧ Runs e.tgt es t

structure Trace (σ : Equiv.Perm V) (x y z : V → ℝ) (l : List (Event V)) : Prop where
  increasing : l.Pairwise (fun e f => e.height < f.height)
  complete : ∀ t, Critical σ x y t ↔ ∃ e ∈ l, e.height = t
  sound : ∀ e ∈ l, Valid σ x y z e
  path : Runs [] l []

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {t h lo : ℝ}
  {s s' : List V} {l : List (Event V)}

theorem slice_of_no_below (a : ∀ t, t < h → ¬Critical σ x y t) :
    Slice σ x y h [] := by
  refine ⟨fun i => ⟨fun hi => (List.not_mem_nil hi).elim,fun hi => ?_⟩,.nil⟩
  rcases hi.below with e|e
  · exact (a _ e (.inl ⟨i,rfl⟩)).elim
  · exact (a _ e (.inl ⟨σ i,rfl⟩)).elim

theorem slice_of_no_above (a : ∀ t, h < t → ¬Critical σ x y t) :
    Slice σ x y h [] := by
  refine ⟨fun i => ⟨fun hi => (List.not_mem_nil hi).elim,fun hi => ?_⟩,.nil⟩
  rcases hi.above with e|e
  · exact (a _ e (.inl ⟨i,rfl⟩)).elim
  · exact (a _ e (.inl ⟨σ i,rfl⟩)).elim

theorem runs_from
    (order : l.Pairwise (fun e f => e.height < f.height))
    (sound : ∀ e ∈ l, Valid σ x y z e)
    (lower : ∀ e ∈ l, lo < e.height)
    (complete : ∀ t, lo < t → Critical σ x y t → ∃ e ∈ l, e.height = t)
    (current : ∀ h, lo < h → Clear σ x y lo h → Slice σ x y h s) :
    Runs s l [] := by
  induction l generalizing lo s with
  | nil =>
    have stop : ∀ t, lo < t → ¬Critical σ x y t := by
      intro t ht ct
      obtain ⟨_,e,_⟩ := complete t ht ct
      exact List.not_mem_nil e
    obtain ⟨h,hh⟩ := exists_gt lo
    have clear : Clear σ x y lo h := by
      rintro t (⟨le,lt⟩|⟨lt,_⟩)
      · exact (not_lt_of_ge le (lt.trans hh)).elim
      · exact stop _ lt
    exact (current h hh clear).unique (slice_of_no_above fun t ht => stop t (hh.trans ht))
  | cons e es ih =>
    obtain ⟨less,order'⟩ := List.pairwise_cons.mp order
    have valid := sound e (List.mem_cons_self ..)
    have gap : ∀ t, lo < t → t < e.height → ¬Critical σ x y t := by
      intro t lt gt ct
      obtain ⟨a,ha,rfl⟩ := complete t lt ct
      rcases List.mem_cons.mp ha with rfl|ha
      · exact lt_irrefl _ gt
      · exact lt_asymm gt (less a ha)
    have elo := lower e (List.mem_cons_self ..)
    obtain ⟨h,lh,he⟩ := exists_between elo
    have cl : Clear σ x y lo h := by
      rintro t (⟨le,lt⟩|⟨lt,le⟩)
      · exact (not_lt_of_ge le (lt.trans lh)).elim
      · exact gap _ lt (le.trans_lt he)
    have cr : Clear σ x y e.height h := by
      rintro t (⟨le,lt⟩|⟨lt,le⟩)
      · exact gap _ (lh.trans_le le) lt
      · exact (not_lt_of_ge le (he.trans lt)).elim
    refine ⟨(current h lh cl).unique (valid.before h he cr),?_⟩
    refine ih order' (fun a ha => sound a (List.mem_cons_of_mem _ ha)) less ?_ valid.after
    intro t ht ct
    obtain ⟨a,ha,rfl⟩ := complete t (elo.trans ht) ct
    exact ⟨a,(List.mem_cons.mp ha).resolve_left (fun eq => ht.ne (congrArg Event.height eq.symm)),
      rfl⟩

theorem trace_of_sorted
    (order : l.Pairwise (fun e f => e.height < f.height))
    (sound : ∀ e ∈ l, Valid σ x y z e)
    (complete : ∀ t, Critical σ x y t → ∃ e ∈ l, e.height = t) :
    Trace σ x y z l := by
  have all : ∀ t, Critical σ x y t ↔ ∃ e ∈ l, e.height = t := by
    refine fun t => ⟨complete t,?_⟩
    rintro ⟨e,he,rfl⟩
    exact (sound e he).critical
  obtain ⟨b,hb⟩ := (l.map Event.height).finite_toSet.bddBelow
  obtain ⟨lo,hlo⟩ := exists_lt b
  have low : ∀ e ∈ l, lo < e.height := fun e he =>
    hlo.trans_le (hb (List.mem_map.mpr ⟨e,he,rfl⟩))
  refine ⟨order,all,sound,runs_from order sound low (fun t _ => complete t) ?_⟩
  intro h _ g
  apply slice_of_no_below
  intro t lt ct
  obtain ⟨e,he,rfl⟩ := complete t ct
  exact g _ (.inr ⟨low e he,lt.le⟩) ct

theorem scan [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ) :
    ∃ l, Trace σ x y z l := by
  let S : Set ℝ := {t | Critical σ x y t}
  have : Finite S := (critical_finite r s).to_subtype
  have events (t : S) : ∃ e : Event V, e.height = t.val ∧ Valid σ x y z e :=
    Critical.event t.property r s z
  choose ev height valid using events
  obtain ⟨a,mem,ord⟩ := sorted_levels (Set.univ : Set S) Subtype.val Set.finite_univ
    (fun _ _ _ _ e => Subtype.ext e)
  refine ⟨a.map ev,trace_of_sorted ?_ ?_ ?_⟩
  · apply List.pairwise_map.mpr
    exact ord.imp fun {b c} lt => by rw [height,height]; exact lt
  · intro e he
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    exact valid t
  · intro t ct
    let b : S := ⟨t,ct⟩
    exact ⟨ev b,List.mem_map.mpr ⟨b,(mem b).mpr (Set.mem_univ _),rfl⟩,height b⟩

theorem cut_runs
    (order : l.Pairwise (fun e f => e.height < f.height))
    (sound : ∀ e ∈ l, Valid σ x y z e)
    (path : Runs s l [])
    (generic : ¬Critical σ x y h)
    (complete : ∀ t, h < t → Critical σ x y t → ∃ e ∈ l, e.height = t) :
    ∃ pre post state, l = pre ++ post ∧
      (∀ e ∈ pre, e.height < h) ∧ (∀ e ∈ post, h < e.height) ∧
      Runs s pre state ∧ Runs state post [] ∧ Slice σ x y h state := by
  induction l generalizing s with
  | nil =>
    refine ⟨[],[],[],rfl,by simp,by simp,path,rfl,slice_of_no_above ?_⟩
    intro t ht ct
    obtain ⟨_,a,_⟩ := complete t ht ct
    exact List.not_mem_nil a
  | cons e es ih =>
    obtain ⟨less,order'⟩ := List.pairwise_cons.mp order
    have valid := sound e (List.mem_cons_self ..)
    obtain ⟨src,next⟩ := path
    rcases lt_or_gt_of_ne (show e.height ≠ h from fun eq => generic (eq ▸ valid.critical))
      with lt|lt
    · have all : ∀ t, h < t → Critical σ x y t → ∃ a ∈ es, a.height = t := by
        intro t ht ct
        obtain ⟨a,ha,rfl⟩ := complete t ht ct
        exact ⟨a,(List.mem_cons.mp ha).resolve_left
          (fun eq => (lt.trans ht).ne (congrArg Event.height eq.symm)),rfl⟩
      obtain ⟨pre,post,state,eq,p,q,b,c,u⟩ :=
        ih order' (fun a ha => sound a (List.mem_cons_of_mem _ ha)) next all
      refine ⟨e::pre,post,state,by rw [eq,List.cons_append],?_,q,⟨src,b⟩,c,u⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact lt
      · exact p a ha
    · have above : ∀ a ∈ e :: es, h < a.height := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact lt
        · exact lt.trans (less a ha)
      refine ⟨[],e::es,e.src,rfl,by simp,above,src,⟨rfl,next⟩,valid.before h lt ?_⟩
      rintro t (⟨le,gt⟩|⟨le,gt⟩) ct
      · have ht : h < t := lt_of_le_of_ne le (fun eq => generic (eq.symm ▸ ct))
        obtain ⟨a,ha,rfl⟩ := complete t ht ct
        rcases List.mem_cons.mp ha with rfl|ha
        · exact lt_irrefl _ gt
        · exact lt_asymm gt (less a ha)
      · exact not_lt_of_ge gt (lt.trans le)

theorem Trace.slice (T : Trace σ x y z l) (generic : ¬Critical σ x y h) :
    ∃ pre post state, l = pre ++ post ∧
      (∀ e ∈ pre, e.height < h) ∧ (∀ e ∈ post, h < e.height) ∧
      Runs [] pre state ∧ Runs state post [] ∧ Slice σ x y h state :=
  cut_runs T.increasing T.sound T.path generic (fun t _ => (T.complete t).mp)

theorem Trace.eq_of_height_eq (T : Trace σ x y z l) {a b : Event V}
    (ha : a ∈ l) (hb : b ∈ l) (e : a.height = b.height) : a = b := by
  let R (a b : Event V) := a.height ≠ b.height
  have : Std.Symm R := ⟨fun _ _ f => Ne.symm f⟩
  have p : l.Pairwise R := T.increasing.imp fun f => f.ne
  by_contra ne
  exact p.forall ha hb ne e

theorem Trace.unique (T : Trace σ x y z l) (ct : Critical σ x y t) :
    ∃! e, e ∈ l ∧ e.height = t := by
  obtain ⟨e,he,rfl⟩ := (T.complete t).mp ct
  exact ⟨e,⟨he,rfl⟩,fun _ h => T.eq_of_height_eq h.1 he h.2⟩

def Move.vertex : Move V → Option V
  | .birth v .. | .death v .. | .pass v .. => some v
  | .cross .. => none

theorem Trace.vertex (T : Trace σ x y z l) (r : Regular x y) (s : NoShort σ) (v : V) :
    ∃! e, e ∈ l ∧ e.height = y v ∧ e.move.vertex = some v := by
  obtain ⟨e,he,ht⟩ := (T.complete (y v)).mp (.inl ⟨v,rfl⟩)
  refine ⟨e,⟨he,ht,?_⟩,fun _ h => T.eq_of_height_eq h.1 he (h.2.1.trans ht.symm)⟩
  have a := (T.sound e he).action
  rw [ht] at a
  generalize e.move = m at a ⊢
  cases a with
  | birth w _ _ yt | death w _ _ yt | pass w _ _ yt =>
    exact congrArg some (r.inj yt)
  | cross _ _ _ H => exact (H.not_vertex r s v rfl).elim

theorem Trace.crossing (T : Trace σ x y z l) (r : Regular x y) (s : NoShort σ)
    {i j : V} (H : Hit σ x y i j t) :
    ∃! e, e ∈ l ∧ e.height = t ∧
      ∃ a b over, e.move = .cross a b over ∧ EdgeEq i j a b ∧
        edgeSlope σ x y b < edgeSlope σ x y a ∧
        (over = true ↔ edgeAt σ z y b t < edgeAt σ z y a t) := by
  obtain ⟨e,he,ht⟩ := (T.complete t).mp (.inr ⟨i,j,H⟩)
  refine ⟨e,⟨he,ht,?_⟩,fun _ h => T.eq_of_height_eq h.1 he (h.2.1.trans ht.symm)⟩
  have a := (T.sound e he).action
  rw [ht] at a
  generalize e.move = m at a ⊢
  cases a with
  | birth w _ _ yt | death w _ _ yt | pass w _ _ yt => exact (H.not_vertex r s w yt.symm).elim
  | cross a b over K ord iff => exact ⟨a,b,over,rfl,H.unique K r s,ord,iff⟩

end LeanK6.Divisibility.LinkPosition
end

