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
public import LeanK6.LinkInvariants.GeneralPosition.LocalConstancy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

variable {I : Type*} {C : Type} {σ : Equiv.Perm V} {x y z : V → ℝ} {i : V}
  {π : V → I} {mark : I → V} {color : V → C} {es : List (Event V)} {e : Event V}

def lowerVertex (σ : Equiv.Perm V) (y : V → ℝ) (i : V) : V :=
  if up σ y i then i else σ i

theorem lowerVertex_height (σ : Equiv.Perm V) (y : V → ℝ) (i : V) :
    y (lowerVertex σ y i) = min (y i) (y (σ i)) := by
  by_cases h : y i < y (σ i)
  · simp [lowerVertex,up,h,min_eq_left h.le]
  · simp [lowerVertex,up,h,min_eq_right (le_of_not_gt h)]

def Entry (σ : Equiv.Perm V) (y : V → ℝ) (es : List (Event V)) (i : V) (e : Event V) : Prop :=
  e ∈ es ∧ e.move.vertex = some (lowerVertex σ y i) ∧
    e.height = min (y i) (y (σ i)) ∧ i ∈ e.move.introduced ∧
    i ∉ e.src ∧ i ∈ e.tgt ∧ ∀ f ∈ es, f.height < e.height → i ∉ f.src ∧ i ∉ f.tgt

theorem marked_id (k : V → ℤ) : marked id id k = k := by
  funext i
  simp [marked]

theorem Trace.edge_signs (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ)
    (k : V → ℤ) (i : V) : onComponent id i (twistLog es k) = curlSigns (k i) := by
  have h := T.marked_signs r s (show Function.RightInverse (id : V → V) id from fun _ => rfl) k i
  rw [marked_id] at h
  exact h

variable [Finite V]

theorem Valid.entering_iff (a : Valid σ x y z e) (r : Regular x y) (s : NoShort σ) (i : V) :
    i ∈ e.move.introduced ↔ i ∉ e.src ∧ i ∈ e.tgt := by
  obtain ⟨h,le,g⟩ := clear_before r s e.height
  obtain ⟨h',le',g'⟩ := clear_after r s e.height
  rw [a.action.introduced_iff r s,← lower_endpoint (r.inj.ne (s.step i)),
    (a.before h le g).mem,(a.after h' le' g').mem]
  constructor
  · rintro ⟨en,ab⟩
    rw [g.active_before le en,g'.active_after le' en]
    exact ⟨en.not_below ab,ab⟩
  · rintro ⟨no,yes⟩
    have en : EndAt σ y i e.height := by
      by_contra ne
      exact no (g.active ((g'.stable ne).mp yes))
    exact ⟨en,(g'.active_after le' en).mp yes⟩

theorem Valid.before_lower (a : Valid σ x y z e) (r : Regular x y) (s : NoShort σ)
    (lt : e.height < min (y i) (y (σ i))) : i ∉ e.src ∧ i ∉ e.tgt := by
  obtain ⟨h,le,g⟩ := clear_before r s e.height
  obtain ⟨h',le',g'⟩ := clear_after r s e.height
  obtain ⟨l1,l2⟩ := lt_min_iff.mp lt
  have nb : ¬Below σ y i e.height :=
    fun b => b.elim (lt_asymm l1) (lt_asymm l2)
  have ne : ¬EndAt σ y i e.height :=
    fun b => b.elim l1.ne' l2.ne'
  rw [(a.before h le g).mem,(a.after h' le' g').mem,g.stable ne,g'.stable ne]
  exact ⟨fun b => nb b.below,fun b => nb b.below⟩

theorem Trace.entry (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ) (i : V) :
    ∃! e, Entry σ y es i e := by
  obtain ⟨e,⟨he,hi,ht⟩,unique⟩ := T.introduced_unique r s i
  obtain ⟨f,⟨hf,hv,hm⟩,_⟩ := T.vertex r s (lowerVertex σ y i)
  rw [lowerVertex_height σ y i] at hv
  obtain rfl := T.eq_of_height_eq he hf (ht.trans hv.symm)
  obtain ⟨a,b⟩ := ((T.sound e he).entering_iff r s i).mp hi
  refine ⟨e,⟨he,hm,ht,hi,a,b,?_⟩,fun g G => unique g ⟨G.1,G.2.2.2.1,G.2.2.1⟩⟩
  exact fun f hf lt => (T.sound f hf).before_lower r s (lt.trans_eq ht)

theorem correction_at_edge (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) (k : V → ℤ) (i : V) :
    onComponent id i (correctionRecord r s z hc k) = curlSigns (k i) := by
  obtain ⟨es,T,A⟩ := corrected_draws r s z hc k
  rw [A.record,T.edge_signs r s]

theorem prescribed_edge (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) (w : I → ℤ)
    (h : Function.RightInverse mark π) (c : I) :
    onComponent id (mark c) (correctionRecord r s z hc (marked π mark w)) = curlSigns (w c) := by
  rw [correction_at_edge,marked_at h]

theorem unmarked_edge (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) (w : I → ℤ) (h : mark (π i) ≠ i) :
    onComponent id i (correctionRecord r s z hc (marked π mark w)) = [] := by
  rw [correction_at_edge,marked_off w h,curlSigns_zero]

theorem prescribed_trace (r : Regular x y) (s : NoShort σ) (D : InteriorsDisjoint σ x y z)
    (hc : ∀ i, color (σ i) = color i) (h : Function.RightInverse mark π) (w : I → ℤ) :
    let k := marked π mark w
    let L := correctionRecord r s z hc k
    ∃! es, Trace σ x y z es ∧ (∀ e ∈ es, StrictDepth σ y z e) ∧
      Realizes σ x y z color es [] [] (diagram r s z hc) ∧
      Twisted σ x y z color k es [] [] (correctedDiagram r s z hc k) L ∧
      ∀ c, (∃! e, Entry σ y es (mark c) e) ∧
        onComponent id (mark c) L = curlSigns (w c) ∧
        winding (onComponent π c L) = w c ∧ (onComponent π c L).length = (w c).natAbs := by
  obtain ⟨es,⟨T,d,H⟩,_⟩ := corrected_spatial r s z hc D (marked π mark w)
  exact ⟨es,⟨T,d,diagram_realizes r s hc T,H,fun c =>
    ⟨T.entry r s _,prescribed_edge r s z hc w h c,prescribed_winding r s z hc h w c,
      prescribed_length r s z hc h w c⟩⟩,fun _ A => A.1.determined T r s⟩

end LeanK6.Divisibility.LinkPosition
end

