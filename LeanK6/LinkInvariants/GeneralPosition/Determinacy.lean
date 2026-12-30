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
public import LeanK6.LinkInvariants.GeneralPosition.Orientation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {t h c d : ℝ} {m n : Move V}
  {l k : List V} {e f : Event V} {es fs : List (Event V)}

theorem clear_before [Finite V] (r : Regular x y) (s : NoShort σ) (t : ℝ) :
    ∃ h, h < t ∧ Clear σ x y t h := by
  obtain ⟨b,bt⟩ := exists_lt t
  have fin := ((critical_finite r s).inter_of_left (Set.Iio t)).insert b
  obtain ⟨a,ha,max⟩ := fin.exists_maximal ⟨b,Set.mem_insert _ _⟩
  have at' : a < t := by
    rcases ha with rfl | ha
    · exact bt
    · exact ha.2
  obtain ⟨h,ah,ht⟩ := exists_between at'
  refine ⟨h,ht,?_⟩
  rintro u (⟨le,lt⟩|⟨lt,le⟩) ct
  · exact not_lt_of_ge (max (.inr ⟨ct,lt⟩) (ah.le.trans le)) (ah.trans_le le)
  · exact not_lt_of_ge le (ht.trans lt)

theorem clear_after [Finite V] (r : Regular x y) (s : NoShort σ) (t : ℝ) :
    ∃ h, t < h ∧ Clear σ x y t h := by
  obtain ⟨b,tb⟩ := exists_gt t
  have fin := ((critical_finite r s).inter_of_left (Set.Ioi t)).insert b
  obtain ⟨a,ha,min⟩ := fin.exists_minimal ⟨b,Set.mem_insert _ _⟩
  have ta : t < a := by
    rcases ha with rfl | ha
    · exact tb
    · exact ha.2
  obtain ⟨h,th,ha⟩ := exists_between ta
  refine ⟨h,th,?_⟩
  rintro u (⟨le,lt⟩|⟨lt,le⟩) ct
  · exact not_lt_of_ge le (lt.trans th)
  · exact not_lt_of_ge (min (.inr ⟨ct,lt⟩) (le.trans ha.le)) (le.trans_lt ha)

theorem Core.unique (a : Core σ x y t c) (b : Core σ x y t d) (ct : Critical σ x y t) :
    c = d := by
  rcases ct with ⟨v,rfl⟩|⟨i,j,H⟩
  · exact (a.endpoint v (.inl rfl)).symm.trans (b.endpoint v (.inl rfl))
  · exact (a.crossing i j H).symm.trans (b.crossing i j H)

theorem Center.nodup (a : Center σ x y t c h l) : l.Nodup :=
  a.sorted.imp (S := (· ≠ ·)) fun {i j} hij he =>
    (show edgeAt σ x y i h < edgeAt σ x y j h from hij).ne (by rw [he])

theorem Center.unique (a : Center σ x y t c h l) (b : Center σ x y t c h k) : l = k := by
  apply List.Perm.eq_of_pairwise _ a.sorted b.sorted
  · exact (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr
      fun i => (a.mem i).trans (b.mem i).symm
  · exact fun _ _ _ _ hab hba => (lt_asymm hab hba).elim

theorem AtMove.eq_of_words (a : AtMove σ x y z t m) (b : AtMove σ x y z t n)
    (r : Regular x y) (es : m.src = n.src) (et : m.tgt = n.tgt) : m = n := by
  cases a <;> cases b <;> simp [Move.src, Move.tgt] at es et
  · rename_i v i j hv _ _ _ _ w k l hw _ _ _ _
    rw [r.inj (hv.trans hw.symm),et.1,et.2]
  · rename_i v i j hv _ _ _ _ w k l hw _ _ _ _
    rw [r.inj (hv.trans hw.symm),es.1,es.2]
  · rename_i v i j hv _ _ _ w k l hw _ _ _
    rw [r.inj (hv.trans hw.symm),es,et]
  · rename_i i j over _ _ ho k l under _ _ hu
    obtain ⟨rfl,rfl⟩ := es
    rw [Bool.eq_iff_iff.mpr (ho.trans hu.symm)]

theorem AtMove.determined [Finite V] (a : AtMove σ x y z t m) (b : AtMove σ x y z t n)
    (r : Regular x y) (s : NoShort σ) : m = n := by
  obtain ⟨c,p⟩ := a.patch r s
  obtain ⟨d,q⟩ := b.patch r s
  obtain rfl := p.core.unique q.core a.critical
  obtain ⟨h,le,g⟩ := clear_before r s t
  obtain ⟨h',le',g'⟩ := clear_after r s t
  exact a.eq_of_words b r ((p.before h le g).unique (q.before h le g))
    ((p.after h' le' g').unique (q.after h' le' g'))

theorem split_nodup {a b c d m : List V}
    (nd : (a ++ m ++ b).Nodup) (eq : a ++ m ++ b = c ++ m ++ d) (ne : m ≠ []) :
    a = c ∧ b = d := by
  classical
  rw [List.append_assoc] at nd
  rw [List.append_assoc,List.append_assoc] at eq
  have nd' := eq ▸ nd
  cases m with
  | nil => exact (ne rfl).elim
  | cons i tail =>
    have ia : i ∉ a := fun hi =>
      (List.nodup_append.mp nd).2.2 i hi i (by simp) rfl
    have ic : i ∉ c := fun hi =>
      (List.nodup_append.mp nd').2.2 i hi i (by simp) rfl
    have len := congrArg (List.idxOf i) eq
    rw [List.idxOf_append_of_notMem ia,List.idxOf_append_of_notMem ic] at len
    simp at len
    obtain ⟨ac,bd⟩ := List.append_inj eq len
    exact ⟨ac,List.append_cancel_left bd⟩

theorem Valid.determined [Finite V] (a : Valid σ x y z e) (b : Valid σ x y z f)
    (r : Regular x y) (s : NoShort σ) (ht : e.height = f.height) : e = f := by
  obtain ⟨t,left,right,m⟩ := e
  obtain ⟨u,left',right',n⟩ := f
  change t = u at ht
  subst u
  have am : AtMove σ x y z t m := a.action
  have bm : AtMove σ x y z t n := b.action
  obtain rfl := am.determined bm r s
  have sides : left = left' ∧ right = right' := by
    by_cases ne : m.src ≠ []
    · obtain ⟨h,le,g⟩ := clear_before r s t
      have A := a.before h le g
      exact split_nodup A.nodup (A.unique (b.before h le g)) ne
    · have nt : m.tgt ≠ [] := by cases m <;> simp [Move.src,Move.tgt] at ne ⊢
      obtain ⟨h,le,g⟩ := clear_after r s t
      have A := a.after h le g
      exact split_nodup A.nodup (A.unique (b.after h le g)) nt
  rw [sides.1,sides.2]

theorem Trace.mem_of_valid [Finite V] (T : Trace σ x y z es) (r : Regular x y)
    (s : NoShort σ) (a : Valid σ x y z e) : e ∈ es := by
  obtain ⟨f,hf,ht⟩ := (T.complete _).mp a.critical
  exact ((T.sound f hf).determined a r s ht) ▸ hf

theorem Trace.nodup (T : Trace σ x y z es) : es.Nodup :=
  T.increasing.imp (S := (· ≠ ·)) fun h e => h.ne (congrArg Event.height e)

theorem Trace.determined [Finite V] (T : Trace σ x y z es) (U : Trace σ x y z fs)
    (r : Regular x y) (s : NoShort σ) : es = fs := by
  apply List.Perm.eq_of_pairwise _ T.increasing U.increasing
  · exact (List.perm_ext_iff_of_nodup T.nodup U.nodup).mpr fun e =>
      ⟨fun h => U.mem_of_valid r s (T.sound e h), fun h => T.mem_of_valid r s (U.sound e h)⟩
  · exact fun _ _ _ _ hab hba => (lt_asymm hab hba).elim

end LeanK6.Divisibility.LinkPosition
end

