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
public import LeanK6.LinkInvariants.GeneralPosition.Determinacy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

def Move.introduced : Move V → List V
  | .birth _ i j => [i,j]
  | .pass _ _ j => [j]
  | .death .. | .cross .. => []

def starts (es : List (Event V)) : List V := es.flatMap (fun e => e.move.introduced)

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {i j v : V} {t : ℝ}
  {m : Move V} {e : Event V} {es : List (Event V)}

theorem Incident.endpoint (a : Incident σ v i j) (r : Regular x y) (k : V) :
    EndAt σ y k (y v) ↔ k = i ∨ k = j := by
  rw [a.mem]
  exact ⟨fun h => h.elim (fun f => .inr (r.inj f)) (fun f => .inl (r.inj f)),
    fun h => h.elim (fun f => .inr (congrArg y f)) (fun f => .inl (congrArg y f))⟩

theorem lower_endpoint (ne : y i ≠ y (σ i)) :
    EndAt σ y i t ∧ Above σ y i t ↔ min (y i) (y (σ i)) = t := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le]
    refine ⟨fun a => ?_,fun e => ⟨.inl e,.inr (e ▸ h)⟩⟩
    exact a.1.resolve_right fun e => a.2.elim
      (fun k => (h.trans_le e.le).not_ge k.le)
      (fun k => k.ne e.symm)
  · rw [min_eq_right h.le]
    refine ⟨fun a => ?_,fun e => ⟨.inr e,.inl (e ▸ h)⟩⟩
    exact a.1.resolve_left fun e => a.2.elim
      (fun k => k.ne e.symm)
      (fun k => (h.trans_le e.le).not_ge k.le)

theorem AtMove.introduced_nodup (a : AtMove σ x y z t m) (s : NoShort σ) :
    m.introduced.Nodup := by
  cases a with
  | birth _ _ _ _ inc => simp [Move.introduced,inc.ne s]
  | death | pass | cross => simp [Move.introduced]

theorem AtMove.introduced_iff (a : AtMove σ x y z t m) (r : Regular x y)
    (s : NoShort σ) (k : V) :
    k ∈ m.introduced ↔ min (y k) (y (σ k)) = t := by
  rw [← lower_endpoint (r.inj.ne (s.step k))]
  cases a with
  | birth v i j yt inc hi hj =>
    subst t
    rw [inc.endpoint r k]
    simp only [Move.introduced,List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    rcases h with rfl|rfl
    · exact hi
    · exact hj
  | death v i j yt inc hi hj =>
    subst t
    rw [inc.endpoint r k]
    refine ⟨fun h => (List.not_mem_nil h).elim,?_⟩
    rintro ⟨rfl|rfl,h⟩
    · exact ((inc.endAt y).not_above hi h).elim
    · exact ((inc.symm.endAt y).not_above hj h).elim
  | pass v i j yt inc hi hj =>
    subst t
    rw [inc.endpoint r k]
    simp only [Move.introduced,List.mem_singleton]
    refine ⟨fun eq => ⟨.inr eq,eq.symm ▸ hj⟩,?_⟩
    rintro ⟨rfl|rfl,h⟩
    · exact ((inc.endAt y).not_above hi h).elim
    · rfl
  | cross _ _ _ H =>
    refine ⟨fun h => (List.not_mem_nil h).elim,fun h => ?_⟩
    exact (h.1.elim (H.not_vertex r s k).symm (H.not_vertex r s (σ k)).symm).elim

theorem Trace.starts_nodup (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ) :
    (starts es).Nodup := by
  refine List.nodup_flatMap.mpr
    ⟨fun e he => (T.sound e he).action.introduced_nodup s,?_⟩
  apply T.increasing.imp_of_mem
  intro a b ha hb lt i ia ib
  have A := ((T.sound a ha).action.introduced_iff r s i).mp ia
  have B := ((T.sound b hb).action.introduced_iff r s i).mp ib
  exact lt.ne (A.symm.trans B)

theorem Trace.starts_mem (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ)
    (i : V) : i ∈ starts es := by
  have c : Critical σ x y (min (y i) (y (σ i))) := by
    rcases min_choice (y i) (y (σ i)) with h|h
    · exact .inl ⟨i,h.symm⟩
    · exact .inl ⟨σ i,h.symm⟩
  obtain ⟨e,he,ht⟩ := (T.complete _).mp c
  exact List.mem_flatMap.mpr ⟨e,he,((T.sound e he).action.introduced_iff r s i).mpr ht.symm⟩

theorem Trace.starts_once [DecidableEq V] (T : Trace σ x y z es) (r : Regular x y)
    (s : NoShort σ) (i : V) : (starts es).count i = 1 :=
  List.count_eq_one_of_mem (T.starts_nodup r s) (T.starts_mem r s i)

theorem Trace.introduced_unique (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ)
    (i : V) : ∃! e, e ∈ es ∧ i ∈ e.move.introduced ∧
      e.height = min (y i) (y (σ i)) := by
  obtain ⟨e,he,hi⟩ := List.mem_flatMap.mp (T.starts_mem r s i)
  have ht := ((T.sound e he).action.introduced_iff r s i).mp hi
  exact ⟨e,⟨he,hi,ht.symm⟩,fun _ H => T.eq_of_height_eq H.1 he (H.2.2.trans ht)⟩

end LeanK6.Divisibility.LinkPosition
end

