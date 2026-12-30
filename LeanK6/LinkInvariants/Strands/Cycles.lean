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

public import LeanK6.LinkInvariants.Strands.Segments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

abbrev Loop (σ : Equiv.Perm V) := Quotient (Equiv.Perm.SameCycle.setoid σ)

def loop (σ : Equiv.Perm V) (i : V) : Loop σ := Quotient.mk _ i

theorem loop_eq (σ : Equiv.Perm V) (i j : V) :
    loop σ i = loop σ j ↔ σ.SameCycle i j :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) h⟩

@[simp] theorem loop_out (c : Loop σ) : loop σ c.out = c := Quotient.out_eq c

@[simp] theorem loop_pow (σ : Equiv.Perm V) (i : V) (k : ℤ) :
    loop σ ((σ ^ k) i) = loop σ i := (loop_eq _ _ _).mpr
  (Equiv.Perm.SameCycle.symm ⟨k, rfl⟩)

def steps (c : Loop σ) : ℕ := MulAction.period σ c.out

theorem steps_pos [Finite V] (c : Loop σ) : 0 < (steps c:ℝ) := by
  suffices 0 < steps c by exact_mod_cast this
  change 0 < minimalPeriod σ c.out
  rw [minimalPeriod_pos_iff_mem_periodicPts, injective_iff_periodicPts_eq_univ.mp σ.injective]
  trivial

theorem steps_fix (c : Loop σ) (k : ℤ) :
    (σ ^ k) c.out = c.out ↔ (steps c : ℤ) ∣ k :=
  MulAction.zpow_smul_eq_iff_period_dvd (g := σ) (a := c.out)

def follow (σ : Equiv.Perm V) (x : V → E3) (i : V) (t : ℝ) : E3 :=
  blend (x ((σ^⌊t⌋) i)) (x (σ ((σ^⌊t⌋) i))) (Int.fract t)

def track (σ : Equiv.Perm V) (x : V → E3) (c : Loop σ) (t : ℝ) : E3 :=
  follow σ x c.out (steps c*t)

theorem follow_add (σ : Equiv.Perm V) (x : V → E3) (i : V) (t : ℝ) (k : ℤ) :
    follow σ x i (t+k) = follow σ x ((σ^k) i) t := by
  rw [follow,Int.fract_add_intCast,Int.floor_add_intCast,zpow_add,Equiv.Perm.mul_apply,follow]

theorem follow_unit (σ : Equiv.Perm V) (x : V → E3) (i : V) (m : t ∈ Icc (0:ℝ) 1) :
    follow σ x i t = blend (x i) (x (σ i)) t := by
  rcases m.2.eq_or_lt with rfl|r
  · simp [follow]
  simp only [follow,Int.floor_eq_zero_iff.mpr ⟨m.1,r⟩,Int.fract_eq_self.mpr ⟨m.1,r⟩,zpow_zero,
    Equiv.Perm.one_apply]

theorem track_periodic (σ : Equiv.Perm V) (x : V → E3) (c : Loop σ) :
    Periodic (track σ x c) 1 := by
  intro t
  have e := (steps_fix c (steps c)).mpr dvd_rfl
  have r := follow_add σ x c.out (steps c * t) (steps c)
  rw [e, Int.cast_natCast] at r
  rw [track, mul_add, mul_one, r, track]

variable {x : V → E3}

theorem follow_unique (h : Clear x (x ∘ σ)) (e : follow σ x i s = follow σ x j t) :
    ∃ k : ℤ, s = t+k ∧ (σ^k) i = j := by
  obtain ⟨u,v⟩ := h (i:=(σ^⌊s⌋) i) (j:=(σ^⌊t⌋) j)
    ⟨Int.fract_nonneg s,Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩ e
  refine ⟨⌊s⌋-⌊t⌋,?_,(σ^⌊t⌋).injective ?_⟩
  · rw [Int.cast_sub]
    unfold Int.fract at v
    linarith
  rw [← Equiv.Perm.mul_apply,← zpow_add,add_sub_cancel]
  exact u

theorem track_embedded [Finite V] (h : Clear x (x ∘ σ)) : Embedded (track σ x) := by
  intro c d s t e
  obtain ⟨k,b,p⟩ := follow_unique h e
  have g : c = d := by
    rw [← loop_out c,← loop_out d,loop_eq]
    exact ⟨k,p⟩
  subst d
  obtain ⟨j,rfl⟩ := (steps_fix c k).mp p
  refine ⟨rfl,j,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,← mul_add] at b
  exact mul_left_cancel₀ (steps_pos c).ne' b

end LeanK6.Divisibility.Strands
end

