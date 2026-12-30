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
public import LeanK6.LinkInvariants.GeneralPosition.Generic
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

structure NoShort (σ : Equiv.Perm V) : Prop where
  step : ∀ i, i ≠ σ i
  twice : ∀ i, i ≠ σ (σ i)

def edgeAt (σ : Equiv.Perm V) (x y : V → ℝ) (i : V) (t : ℝ) : ℝ :=
  xAt x y i (σ i) t

def edgeSlope (σ : Equiv.Perm V) (x y : V → ℝ) (i : V) : ℝ :=
  slope x y i (σ i)

def Active (σ : Equiv.Perm V) (y : V → ℝ) (i : V) (t : ℝ) : Prop :=
  (y i < t ∧ t < y (σ i)) ∨ (y (σ i) < t ∧ t < y i)

def Below (σ : Equiv.Perm V) (y : V → ℝ) (i : V) (t : ℝ) : Prop :=
  y i < t ∨ y (σ i) < t

def Above (σ : Equiv.Perm V) (y : V → ℝ) (i : V) (t : ℝ) : Prop :=
  t < y i ∨ t < y (σ i)

def Incident (σ : Equiv.Perm V) (v i j : V) : Prop :=
  EdgeEq i j (σ.symm v) v

structure Hit (σ : Equiv.Perm V) (x y : V → ℝ) (i j : V) (t : ℝ) : Prop where
  ne : i ≠ j
  first : Active σ y i t
  second : Active σ y j t
  equal : edgeAt σ x y i t = edgeAt σ x y j t

def Critical (σ : Equiv.Perm V) (x y : V → ℝ) (t : ℝ) : Prop :=
  (∃ v, y v = t) ∨ ∃ i j, Hit σ x y i j t

variable {σ : Equiv.Perm V} {x y : V → ℝ} {i j k l v : V} {t h : ℝ}

theorem NoShort.pred (s : NoShort σ) (v : V) : σ.symm v ≠ v := by
  intro h
  exact s.step v (σ.symm_apply_eq.mp h)

theorem NoShort.edge_eq (s : NoShort σ) (h : EdgeEq i (σ i) j (σ j)) : i = j := by
  rcases h with ⟨rfl,_⟩ | ⟨e,f⟩
  · rfl
  · exact (s.twice i (e.trans (congrArg σ f.symm))).elim

theorem Active.below (a : Active σ y i t) : Below σ y i t :=
  a.elim (fun h => .inl h.1) (fun h => .inr h.1)

theorem Active.above (a : Active σ y i t) : Above σ y i t :=
  a.elim (fun h => .inr h.2) (fun h => .inl h.2)

theorem active_iff : Active σ y i t ↔ Below σ y i t ∧ Above σ y i t := by
  refine ⟨fun a => ⟨a.below,a.above⟩,?_⟩
  rintro ⟨a|a,b|b⟩
  · exact (not_lt_of_ge a.le b).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (not_lt_of_ge a.le b).elim

theorem Active.ne_first (a : Active σ y i t) : t ≠ y i :=
  a.elim (fun h => h.1.ne') (fun h => h.2.ne)

theorem Active.ne_second (a : Active σ y i t) : t ≠ y (σ i) :=
  a.elim (fun h => h.2.ne) (fun h => h.1.ne')

theorem Incident.symm (hv : Incident σ v i j) : Incident σ v j i := by
  rcases hv with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact .inr ⟨hj,hi⟩
  · exact .inl ⟨hj,hi⟩

theorem Incident.mem (hv : Incident σ v i j) (k : V) : k = i ∨ k = j ↔ σ k = v ∨ k = v := by
  have hk : k = σ.symm v ↔ σ k = v := by
    rw [eq_comm, σ.symm_apply_eq, eq_comm (a := σ k)]
  rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [hk]
  · rw [hk, or_comm]

theorem Incident.first (hv : Incident σ v i j) : σ i = v ∨ i = v :=
  (hv.mem i).mp (.inl rfl)

theorem Incident.second (hv : Incident σ v i j) : σ j = v ∨ j = v :=
  hv.symm.first

theorem Incident.ne (hv : Incident σ v i j) (s : NoShort σ) : i ≠ j := by
  rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact s.pred _
  · exact (s.pred _).symm

@[simp] theorem edgeAt_first (σ : Equiv.Perm V) (x y : V → ℝ) (i : V) :
    edgeAt σ x y i (y i) = x i :=
  xAt_first x y i (σ i)

theorem Regular.edgeAt_second (r : Regular x y) (s : NoShort σ) (i : V) :
    edgeAt σ x y i (y (σ i)) = x (σ i) :=
  xAt_second x y i (σ i) (r.inj.ne (s.step i))

theorem Regular.edgeAt_end (r : Regular x y) (s : NoShort σ) (hv : σ i = v ∨ i = v) :
    edgeAt σ x y i (y v) = x v := by
  rcases hv with rfl | rfl
  · exact r.edgeAt_second s i
  · exact edgeAt_first σ x y i

theorem Regular.no_vertex (r : Regular x y) (s : NoShort σ)
    (hi : Active σ y i (y v)) : edgeAt σ x y i (y v) ≠ x v :=
  r.triple i (σ i) v (s.step i)
    (fun e => hi.ne_first (congrArg y e.symm))
    (fun e => hi.ne_second (congrArg y e.symm))

theorem Regular.chain (r : Regular x y) (s : NoShort σ) (i : V) :
    edgeSlope σ x y i ≠ edgeSlope σ x y (σ i) := by
  intro he
  have h₁ := r.edgeAt_second s i
  have h₂ := r.edgeAt_second s (σ i)
  apply r.triple i (σ i) (σ (σ i)) (s.step i) (s.twice i) (s.step (σ i))
  unfold edgeSlope at he
  unfold edgeAt xAt at h₁ h₂
  unfold xAt
  rw [← he] at h₂
  linarith

theorem Incident.slopes (hv : Incident σ v i j) (r : Regular x y) (s : NoShort σ) :
    edgeSlope σ x y i ≠ edgeSlope σ x y j := by
  have h := r.chain s (σ.symm v)
  rw [σ.apply_symm_apply] at h
  rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact h.symm

theorem edge_shift (σ : Equiv.Perm V) (x y : V → ℝ) (i : V) (t h : ℝ) :
    edgeAt σ x y i h = edgeAt σ x y i t + edgeSlope σ x y i * (h - t) := by
  unfold edgeAt xAt edgeSlope
  ring

theorem lt_before (e : edgeAt σ x y i t = edgeAt σ x y j t)
    (hij : edgeSlope σ x y j < edgeSlope σ x y i) (hh : h < t) :
    edgeAt σ x y i h < edgeAt σ x y j h := by
  rw [edge_shift σ x y i t h, edge_shift σ x y j t h, e]
  exact add_lt_add_right (mul_lt_mul_of_neg_right hij (sub_neg.mpr hh)) _

theorem lt_after (e : edgeAt σ x y i t = edgeAt σ x y j t)
    (hij : edgeSlope σ x y i < edgeSlope σ x y j) (hh : t < h) :
    edgeAt σ x y i h < edgeAt σ x y j h := by
  rw [edge_shift σ x y i t h, edge_shift σ x y j t h, e]
  exact add_lt_add_right (mul_lt_mul_of_pos_right hij (sub_pos.mpr hh)) _

theorem Hit.symm (H : Hit σ x y i j t) : Hit σ x y j i t :=
  ⟨H.ne.symm,H.second,H.first,H.equal.symm⟩

theorem Hit.disjoint (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ) :
    σ i ≠ j := by
  rintro rfl
  have hj := r.chain s i
  apply hj
  have e := H.equal
  rw [edge_shift σ x y i (y (σ i)) t, edge_shift σ x y (σ i) (y (σ i)) t,
    r.edgeAt_second s i, edgeAt_first] at e
  exact mul_right_cancel₀ (sub_ne_zero.mpr H.first.ne_second) (add_left_cancel e)

def Hit.pairing (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ) :
    Pairing V :=
  ⟨i,σ i,j,σ j,s.step i,H.ne,(H.symm.disjoint r s).symm,H.disjoint r s,
    σ.injective.ne H.ne,s.step j⟩

theorem Hit.slopes (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ) :
    edgeSlope σ x y i ≠ edgeSlope σ x y j :=
  r.parallel (H.pairing r s)

theorem Hit.level (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ) :
    t = (H.pairing r s).level x y :=
  (r.meet_iff (H.pairing r s) t).mp H.equal

theorem Hit.not_vertex (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ) (v : V) :
    t ≠ y v := fun e => r.vertex (H.pairing r s) v ((H.level r s).symm.trans e)

theorem Hit.unique (H : Hit σ x y i j t) (K : Hit σ x y k l t)
    (r : Regular x y) (s : NoShort σ) : EdgeEq i j k l := by
  have e := r.unique (H.pairing r s) (K.pairing r s) ((H.level r s).symm.trans (K.level r s))
  rcases e with ⟨hik,hjl⟩ | ⟨hil,hjk⟩
  · exact .inl ⟨s.edge_eq hik,s.edge_eq hjl⟩
  · exact .inr ⟨s.edge_eq hil,s.edge_eq hjk⟩

theorem critical_finite [Finite V] (r : Regular x y) (s : NoShort σ) :
    {u | Critical σ x y u}.Finite := by
  refine ((Set.finite_range y).union
    (Set.finite_range fun p : Pairing V => p.level x y)).subset ?_
  rintro u (⟨v,rfl⟩ | ⟨i,j,H⟩)
  · exact .inl ⟨v,rfl⟩
  · exact .inr ⟨H.pairing r s,(H.level r s).symm⟩

end LeanK6.Divisibility.LinkPosition
end

