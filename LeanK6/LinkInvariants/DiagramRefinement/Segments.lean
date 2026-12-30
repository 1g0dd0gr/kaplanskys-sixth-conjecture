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

public import LeanK6.LinkInvariants.DiagramRefinement.Credit
public import LeanK6.LinkInvariants.HeightIntervals.Decide

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

variable {W : Type*} {τ : Equiv.Perm W} {π : W → V}
    {α β γ φ ψ χ : W → ℝ} {d : ℤ} {w : W}
open Layering

structure Finer (σ : Equiv.Perm V) (x y z : V → ℝ)
    (τ : Equiv.Perm W) (α β γ : W → ℝ) (π : W → V) : Prop where
  source : Centered σ x y z
  target : Centered τ α β γ
  orient : ∀ w, up τ β w = up σ y (π w)
  line : ∀ w t, edgeAt τ α β w t = edgeAt σ x y (π w) t
  altitude : ∀ w t, edgeAt τ γ β w t = edgeAt σ z y (π w) t
  covers : ∀ t, Free β t → ∀ i, Active σ y i t ↔ ∃ j, Active τ β j t ∧ π j = i

def Ordinary (σ : Equiv.Perm V) (x y : V → ℝ) (β : W → ℝ) (a : ℝ) : Prop :=
  ¬Critical σ x y a ∧ Free β a

theorem Ordinary.free (e : Ordinary σ x y β a) : Free y a := fun i h => e.1 (.inl ⟨i,h⟩)

namespace Finer
variable (p : Finer σ x y z τ α β γ π) {j k : W}
include p

theorem distinct (e : Free β a) (m : Active τ β j a) (n : Active τ β k a)
    (g : π j = π k) : j = k := by
  by_contra h
  have u := p.target.space a (active_closed m) (active_closed n)
    (by rw [p.line,p.line,g]) (by rw [p.altitude,p.altitude,g]) h
  obtain ⟨w,t,_⟩ := u
  exact e w t

theorem original (e : Free β a) (m : Active τ β j a) : Active σ y (π j) a :=
  (p.covers a e _).mpr ⟨j,m,rfl⟩

theorem separate (e : Ordinary σ x y β a) (m : Active τ β j a) (n : Active τ β k a)
    (g : edgeAt τ α β j a = edgeAt τ α β k a) : j = k := by
  apply p.distinct e.2 m n
  by_contra z
  rw [p.line,p.line] at g
  exact e.1 (.inr ⟨_,_,z,p.original e.2 m,p.original e.2 n,g⟩)

theorem available (e : Ordinary σ x y β a) (c : Controls τ α β γ a φ ψ χ a) :
    ¬Critical τ φ ψ a := by
  have g {j : W} (m : Active τ ψ j a) : Active τ β j a :=
    (c.touches (active_closed m)).cases.resolve_right (not_or.mpr ⟨e.2 _,e.2 _⟩)
  rintro (⟨w,h⟩|⟨i,j,h⟩)
  · exact e.2 w (c.pivot h)
  exact h.ne (p.separate e (g h.first) (g h.second) (c.project h.equal))

theorem original_slice {s' : List W} (e : Ordinary σ x y β a)
    (u : SectionAt τ α β γ a φ ψ χ a s') : Slice σ x y a (s'.map π) := by
  constructor
  · intro i
    rw [List.mem_map,p.covers _ e.2]
    simp only [u.mem]
  rw [List.pairwise_map]
  apply u.slice.sorted.imp_of_mem
  intro j k m n g
  have z : j ≠ k := by rintro rfl; exact lt_irrefl _ g
  unfold LeftOf
  rw [← p.line,← p.line]
  exact lt_of_le_of_ne (le_of_not_gt fun l => lt_asymm (u.ctrl.horizontal _ _ l) g)
    (fun t => z (p.separate e ((u.mem j).mp m) ((u.mem k).mp n) t))

variable [Finite V] [Finite W]
local notation "D" => depth σ x y z h
local notation "H" => depth τ α β γ h

theorem same_level : H j = H k ↔ D (π j) = D (π k) := by
  rw [depth_eq,depth_eq,p.line,p.line,p.altitude,p.altitude]

theorem level_lt : H j < H k ↔ D (π j) < D (π k) := by
  rcases lt_trichotomy (edgeAt τ γ β j h) (edgeAt τ γ β k h) with l|l|l
  · exact iff_of_true (depth_lt l) (depth_lt (by rwa [← p.altitude,← p.altitude]))
  · have u := l
    rw [p.altitude,p.altitude] at u
    rcases lt_trichotomy (edgeAt τ α β j h) (edgeAt τ α β k h) with m|m|m
    · have n := m
      rw [p.line,p.line] at n
      exact iff_of_true (Lower.rank_lt (.inr ⟨l,m⟩)) (Lower.rank_lt (.inr ⟨u,n⟩))
    · have e : H j = H k := depth_eq.mpr ⟨l,m⟩
      simp only [e,p.same_level.mp e,lt_self_iff_false]
    have n := m
    rw [p.line,p.line] at n
    exact iff_of_false (not_lt_of_gt (Lower.rank_lt (.inr ⟨l.symm,m⟩)))
      (not_lt_of_gt (Lower.rank_lt (.inr ⟨u.symm,n⟩)))
  exact iff_of_false (not_lt_of_gt (depth_lt l)) (not_lt_of_gt
    (depth_lt (by rwa [← p.altitude,← p.altitude])))

theorem respects {m : Move W} (u : Respects H m) : Respects (D ∘ π) m := by
  cases m with
  | birth | death | pass => exact p.same_level.mp u
  | cross i j _ =>
    intro n
    exact (u (fun eq => n (p.same_level.mp eq))).trans p.level_lt

end Finer

end LeanK6.Divisibility.Refinement
end

