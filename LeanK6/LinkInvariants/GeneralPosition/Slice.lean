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
public import LeanK6.LinkInvariants.GeneralPosition.Geometry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

theorem sorted_levels (S : Set V) (f : V → ℝ) (fin : S.Finite) (inj : Set.InjOn f S) :
    ∃ l : List V, (∀ i, i ∈ l ↔ i ∈ S) ∧ l.Pairwise (fun i j => f i < f j) := by
  let cmp (i j : V) := decide (f i ≤ f j)
  let l := fin.toFinset.toList
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp, decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have mem : ∀ i, i ∈ l.mergeSort cmp ↔ i ∈ S := fun _ =>
    List.mem_mergeSort.trans (Finset.mem_toList.trans fin.mem_toFinset)
  have nd : (l.mergeSort cmp).Pairwise (· ≠ ·) :=
    List.nodup_mergeSort.mpr fin.toFinset.nodup_toList
  refine ⟨l.mergeSort cmp,mem,?_⟩
  apply ((List.pairwise_mergeSort trans total l).and nd).imp_of_mem
  intro i j hi hj e
  exact lt_of_le_of_ne (of_decide_eq_true e.1)
    (inj.ne ((mem i).mp hi) ((mem j).mp hj) e.2)

def LeftOf (σ : Equiv.Perm V) (x y : V → ℝ) (h : ℝ) (i j : V) : Prop :=
  edgeAt σ x y i h < edgeAt σ x y j h

structure Slice (σ : Equiv.Perm V) (x y : V → ℝ) (h : ℝ) (l : List V) : Prop where
  mem : ∀ i, i ∈ l ↔ Active σ y i h
  sorted : l.Pairwise (LeftOf σ x y h)

def Clear (σ : Equiv.Perm V) (x y : V → ℝ) (t h : ℝ) : Prop :=
  ∀ u, (h ≤ u ∧ u < t ∨ t < u ∧ u ≤ h) → ¬Critical σ x y u

def EndAt (σ : Equiv.Perm V) (y : V → ℝ) (i : V) (t : ℝ) : Prop :=
  y i = t ∨ y (σ i) = t

variable {σ : Equiv.Perm V} {x y : V → ℝ} {i j v : V} {t h u : ℝ} {l l' : List V}

theorem Slice.nodup (a : Slice σ x y h l) : l.Nodup :=
  a.sorted.imp (S := (· ≠ ·)) fun {i j} hij he => (show edgeAt σ x y i h < edgeAt σ x y j h from hij).ne
    (by rw [he])

theorem Slice.unique (a : Slice σ x y h l) (b : Slice σ x y h l') : l = l' := by
  apply List.Perm.eq_of_pairwise _ a.sorted b.sorted
  · exact (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr
      fun i => (a.mem i).trans (b.mem i).symm
  · exact fun _ _ _ _ hab hba => (lt_asymm hab hba).elim

theorem slice_exists [Finite V] (hh : ¬Critical σ x y h) :
    ∃ l, Slice σ x y h l := by
  have inj : Set.InjOn (fun i => edgeAt σ x y i h) {i | Active σ y i h} := by
    intro i hi j hj e
    by_contra ne
    exact hh (.inr ⟨i,j,ne,hi,hj,e⟩)
  obtain ⟨l,a,b⟩ := sorted_levels _ _ (Set.toFinite _) inj
  exact ⟨l,a,b⟩

theorem EndAt.not_active (e : EndAt σ y i t) : ¬Active σ y i t :=
  fun a => e.elim a.ne_first.symm a.ne_second.symm

theorem EndAt.not_below (e : EndAt σ y i t) (a : Above σ y i t) : ¬Below σ y i t :=
  fun b => e.not_active (active_iff.mpr ⟨b,a⟩)

theorem EndAt.not_above (e : EndAt σ y i t) (b : Below σ y i t) : ¬Above σ y i t :=
  fun a => e.not_below a b

theorem EndAt.side (e : EndAt σ y i t) (r : Regular x y) (s : NoShort σ) :
    Below σ y i t ∨ Above σ y i t := by
  rcases e with rfl | rfl
  · rcases lt_or_gt_of_ne (r.inj.ne (s.step i)) with e|e
    · exact .inr (.inr e)
    · exact .inl (.inr e)
  · rcases lt_or_gt_of_ne (r.inj.ne (s.step i)) with e|e
    · exact .inl (.inl e)
    · exact .inr (.inl e)

theorem Clear.below (g : Clear σ x y t h) (le : h < t) (i : V) :
    Below σ y i h ↔ Below σ y i t := by
  have aux (v : V) : y v < h ↔ y v < t := by
    refine ⟨fun hv => hv.trans le, fun hv => ?_⟩
    exact lt_of_not_ge fun hn => g _ (.inl ⟨hn,hv⟩) (.inl ⟨v,rfl⟩)
  exact or_congr (aux i) (aux (σ i))

theorem Clear.above (g : Clear σ x y t h) (le : t < h) (i : V) :
    Above σ y i h ↔ Above σ y i t := by
  have aux (v : V) : h < y v ↔ t < y v := by
    refine ⟨fun hv => le.trans hv, fun hv => ?_⟩
    exact lt_of_not_ge fun hn => g _ (.inr ⟨hv,hn⟩) (.inl ⟨v,rfl⟩)
  exact or_congr (aux i) (aux (σ i))

theorem Clear.before (g : Clear σ x y t h) (le : h < t) (i : V) :
    Active σ y i h ↔ Below σ y i t ∧ (Above σ y i t ∨ EndAt σ y i t) := by
  rw [active_iff, g.below le]
  refine and_congr_right fun _ => ?_
  have aux (v : V) : h < y v ↔ t ≤ y v := by
    refine ⟨fun hv => ?_, fun hv => le.trans_le hv⟩
    exact le_of_not_gt fun he => g _ (.inl ⟨hv.le,he⟩) (.inl ⟨v,rfl⟩)
  unfold Above EndAt
  rw [aux, aux, le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm (a := t) (b := y i),
    eq_comm (a := t) (b := y (σ i))]
  exact or_or_or_comm

theorem Clear.after (g : Clear σ x y t h) (le : t < h) (i : V) :
    Active σ y i h ↔ (Below σ y i t ∨ EndAt σ y i t) ∧ Above σ y i t := by
  rw [active_iff, g.above le]
  refine and_congr_left fun _ => ?_
  have aux (v : V) : y v < h ↔ y v ≤ t := by
    refine ⟨fun hv => ?_, fun hv => hv.trans_lt le⟩
    exact le_of_not_gt fun he => g _ (.inr ⟨he,hv.le⟩) (.inl ⟨v,rfl⟩)
  unfold Below EndAt
  rw [aux, aux, le_iff_lt_or_eq, le_iff_lt_or_eq]
  exact or_or_or_comm

theorem Clear.stable (g : Clear σ x y t h) (ne : ¬EndAt σ y i t) :
    Active σ y i h ↔ Active σ y i t := by
  rcases lt_trichotomy h t with le | rfl | le
  · rw [g.before le, active_iff, or_iff_left ne]
  · rfl
  · rw [g.after le, active_iff, or_iff_left ne]

theorem Clear.active (g : Clear σ x y t h) (a : Active σ y i t) : Active σ y i h :=
  (g.stable (fun e => e.not_active a)).mpr a

theorem Clear.active_before (g : Clear σ x y t h) (le : h < t) (e : EndAt σ y i t) :
    Active σ y i h ↔ Below σ y i t := by
  simp [g.before le, e]

theorem Clear.active_after (g : Clear σ x y t h) (le : t < h) (e : EndAt σ y i t) :
    Active σ y i h ↔ Above σ y i t := by
  simp [g.after le, e]

theorem Clear.interior (g : Clear σ x y t h)
    (a : h ≤ u ∧ u < t ∨ t < u ∧ u ≤ h) : Clear σ x y t u := by
  intro k hk
  apply g
  rcases a with a|a <;> rcases hk with b|b
  · exact .inl ⟨a.1.trans b.1,b.2⟩
  · exact (not_lt_of_ge (b.2.trans a.2.le) b.1).elim
  · exact (not_lt_of_ge b.1 (b.2.trans a.1)).elim
  · exact .inr ⟨b.1,b.2.trans a.2⟩

theorem Clear.segment (g : Clear σ x y t h) (hi : Active σ y i h)
    (a : h ≤ u ∧ u < t ∨ t < u ∧ u ≤ h) : Active σ y i u := by
  have gu := g.interior a
  rcases a with a|a
  · exact (gu.before a.2 i).mpr ((g.before (a.1.trans_lt a.2) i).mp hi)
  · exact (gu.after a.1 i).mpr ((g.after (a.1.trans_le a.2) i).mp hi)

theorem edgeAt_continuous (σ : Equiv.Perm V) (x y : V → ℝ) (i : V) :
    Continuous (edgeAt σ x y i) :=
  continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

theorem Clear.left (g : Clear σ x y t h) (hi : Active σ y i h) (hj : Active σ y j h)
    (ord : LeftOf σ x y t i j) : LeftOf σ x y h i j := by
  let f := fun u => edgeAt σ x y i u - edgeAt σ x y j u
  have cf : Continuous f :=
    (edgeAt_continuous σ x y i).sub (edgeAt_continuous σ x y j)
  have ft : f t < 0 := sub_neg.mpr ord
  apply lt_of_not_ge
  intro bad
  have fh : 0 ≤ f h := sub_nonneg.mpr bad
  obtain ⟨u,hu,e⟩ := intermediate_value_uIcc (a := t) (b := h) cf.continuousOn
    (Set.mem_uIcc.mpr (.inl ⟨ft.le,fh⟩))
  have nt : u ≠ t := fun ut => ft.ne (ut ▸ e)
  have a : h ≤ u ∧ u < t ∨ t < u ∧ u ≤ h := by
    rcases Set.mem_uIcc.mp hu with a | a
    · exact .inr ⟨lt_of_le_of_ne a.1 nt.symm,a.2⟩
    · exact .inl ⟨a.1,lt_of_le_of_ne a.2 nt⟩
  have ne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ ord
  exact g u a (.inr ⟨i,j,ne,g.segment hi a,g.segment hj a,sub_eq_zero.mp e⟩)

end LeanK6.Divisibility.LinkPosition
end

