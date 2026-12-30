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

public import LeanK6.TensorNorms.SimpleObjects.References

/-! # One scalar on each simple, compatible with both members of a dual pair -/
@[expose] public section
noncomputable section
namespace LeanK6.Tower

variable {K S : Type} [Field K] [IsAlgClosed K] [Fintype S]

theorem square_root (u : ℕ → Kˣ) : ∃ t : ℕ → Kˣ, t * t = u := by
  choose r hr using fun n => IsAlgClosed.exists_pow_nat_eq (u n : K) (by decide : 0 < 2)
  have hn (n : ℕ) : r n ≠ 0 := fun h => (u n).ne_zero (by rw [← hr,h]; norm_num)
  refine ⟨fun n => Units.mk0 (r n) (hn n),?_⟩
  funext n
  apply Units.ext
  exact (pow_two _).symm.trans (hr n)

/-- The unit representative is prescribed. For self-dual simples take a
square root, and on a two-element orbit place the scale on one member. -/
theorem factor_scales (s : S → S) (hi : Function.Involutive s) (e : S) (he : s e = e)
    (P : S → (ℕ → Kˣ) → Prop) (hex : ∀ a, ∃ u, P a u) (hop : ∀ a u, P a u → P (s a) u)
    (t : ℕ → Kˣ) (ht : P e (t * t)) :
    ∃ z : S → ℕ → Kˣ, z e = t ∧ ∀ a, P a (z a * z (s a)) := by
  classical
  let f := Fintype.equivFin S
  choose u hu using hex
  choose r hr using fun a => square_root (u a)
  let z : S → ℕ → Kˣ := fun a =>
    if a = e then t else if s a = a then r a else if f a < f (s a) then u a else 1
  have hz : z e = t := if_pos rfl
  refine ⟨z,hz,fun a => ?_⟩
  by_cases ha : a = e
  · subst a
    rw [he,hz]
    exact ht
  have hne : s a ≠ e := fun h => ha (hi.injective (h.trans he.symm))
  by_cases hs : s a = a
  · rw [hs,show z a = r a by simp [z,ha,hs],hr]
    exact hu a
  rcases lt_or_gt_of_ne (f.injective.ne (Ne.symm hs)) with h|h
  · rw [show z a = u a by simp [z,ha,hs,h],
        show z (s a) = 1 by simp [z,hne,hi a,Ne.symm hs,h.not_gt],mul_one]
    exact hu a
  · rw [show z a = 1 by simp [z,ha,hs,h.not_gt],
        show z (s a) = u (s a) by simp [z,hne,hi a,Ne.symm hs,h],one_mul]
    simpa only [hi a] using hop (s a) _ (hu (s a))

end LeanK6.Tower
