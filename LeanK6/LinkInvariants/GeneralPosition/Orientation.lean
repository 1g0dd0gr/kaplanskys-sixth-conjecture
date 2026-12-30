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
public import LeanK6.LinkInvariants.GeneralPosition.Spatial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

def up (σ : Equiv.Perm V) (y : V → ℝ) (i : V) : Bool :=
  decide (y i < y (σ i))

variable {σ : Equiv.Perm V} {y : V → ℝ} {i j v : V} {t : ℝ}

theorem Incident.color {C : Type*} {color : V → C} (hv : Incident σ v i j)
    (hc : ∀ k, color (σ k) = color k) : color i = color j := by
  have h := hc (σ.symm v)
  rw [σ.apply_symm_apply] at h
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.symm
  · exact h

theorem Above.up_start (a : Above σ y i t) (e : y i = t) : up σ y i = true := by
  subst t
  exact decide_eq_true (a.resolve_left (lt_irrefl _))

theorem Above.up_end (a : Above σ y i t) (e : y (σ i) = t) : up σ y i = false := by
  subst t
  exact decide_eq_false (not_lt_of_ge (a.resolve_right (lt_irrefl _)).le)

theorem Below.up_start (b : Below σ y i t) (e : y i = t) : up σ y i = false := by
  subst t
  exact decide_eq_false (not_lt_of_ge (b.resolve_left (lt_irrefl _)).le)

theorem Below.up_end (b : Below σ y i t) (e : y (σ i) = t) : up σ y i = true := by
  subst t
  exact decide_eq_true (b.resolve_right (lt_irrefl _))

theorem Incident.up_birth (hv : Incident σ v i j) (yt : y v = t)
    (hi : Above σ y i t) (hj : Above σ y j t) : up σ y j = !up σ y i := by
  have ep : y (σ (σ.symm v)) = t := by rw [σ.apply_symm_apply,yt]
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hi.up_end ep,hj.up_start yt]; rfl
  · rw [hi.up_start yt,hj.up_end ep]; rfl

theorem Incident.up_death (hv : Incident σ v i j) (yt : y v = t)
    (hi : Below σ y i t) (hj : Below σ y j t) : up σ y i = !up σ y j := by
  have ep : y (σ (σ.symm v)) = t := by rw [σ.apply_symm_apply,yt]
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hi.up_end ep,hj.up_start yt]; rfl
  · rw [hi.up_start yt,hj.up_end ep]; rfl

theorem Incident.up_pass (hv : Incident σ v i j) (yt : y v = t)
    (hi : Below σ y i t) (hj : Above σ y j t) : up σ y i = up σ y j := by
  have ep : y (σ (σ.symm v)) = t := by rw [σ.apply_symm_apply,yt]
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hi.up_end ep,hj.up_start yt]
  · rw [hi.up_start yt,hj.up_end ep]

end LeanK6.Divisibility.LinkPosition
end

