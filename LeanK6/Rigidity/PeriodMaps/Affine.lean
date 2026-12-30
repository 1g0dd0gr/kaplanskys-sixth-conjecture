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

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Affine monodromy of periods on spheres (§§4.1, 4.4, 4.6)

The inverse transport along the path traversed first is the left factor.
A linear action and a crossed homomorphism describe the affine action
of a closed one-form.
-/

noncomputable section
namespace LeanK6.PeriodMaps

variable {K G E : Type*} [Field K] [Group G] [AddCommGroup E] [Module K E]

/-- A one-cocycle, with the representation included to fix conventions. -/
structure Period (K G E : Type*) [Field K] [Group G] [AddCommGroup E] [Module K E] where
  T : G →* Module.End K E
  b : G → E
  cross : ∀ g h, b (g * h) = b g + T g (b h)

namespace Period

variable (p : Period K G E)

/-- The affine transport associated to a period. -/
def act (g : G) (x : E) : E := p.T g x + p.b g

@[simp] theorem b_one : p.b 1 = 0 := by
  have h := p.cross 1 1
  simpa using h.symm

@[simp] theorem act_one (x : E) : p.act 1 x = x := by simp [act]

theorem act_mul (g h : G) (x : E) :
    p.act (g * h) x = p.act g (p.act h x) := by
  simp only [act, p.cross, map_mul, mul_apply_eq_comp, map_add]
  abel

theorem act_inv (g : G) (x : E) : p.act g⁻¹ (p.act g x) = x := by
  rw [← p.act_mul, inv_mul_cancel, p.act_one]

/-- The zero class criterion for a cocycle as an equality of functions. -/
def Principal : Prop := ∃ z, ∀ g, p.b g = z - p.T g z

theorem principal_iff : p.Principal ↔ ∃ z, ∀ g, p.act g z = z := by
  unfold Principal act
  apply exists_congr
  intro z
  apply forall_congr'
  intro g
  rw [eq_sub_iff_add_eq, add_comm]

theorem fixed_of_generators {S : Set G} {z : E}
    (gen : Subgroup.closure S = ⊤)
    (fix : ∀ g ∈ S, p.act g z = z) (g : G) : p.act g z = z := by
  have hg : g ∈ Subgroup.closure S := by rw [gen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact fix x hx
  | one => exact p.act_one z
  | mul x y _ _ hx hy => rw [p.act_mul, hy, hx]
  | inv x _ hx => simpa only [hx] using p.act_inv x z

/-- The two-bracket argument, allowing additional marking rotations.
The signs are fixed by the return along the interval. -/
theorem four_point_fixed {g₀ g₁ : G} {rot : Set G} {ξ P₀ P₁ : E}
    (gen : Subgroup.closure (insert g₀ (insert g₁ rot)) = ⊤)
    (mark : ∀ g ∈ rot, ∀ z, p.act g z = z)
    (b₀ : p.b g₀ = 0) (b₁ : p.b g₁ = ξ - p.T g₁ ξ)
    (decomp : ξ = P₁ - P₀) (h₀ : p.T g₀ P₀ = P₀) (h₁ : p.T g₁ P₁ = P₁) :
    ∀ g, p.act g (-P₀) = -P₀ := by
  apply p.fixed_of_generators gen
  intro g hg
  rcases hg with (rfl | rfl | hg)
  · simp [act, b₀, h₀]
  · simp only [act, map_neg, b₁, decomp, map_sub, h₁]
    abel
  · exact mark g hg _

theorem single_period_pow (g : G) (z : E) (h : p.act g z = z) (n : ℕ) :
    p.act (g ^ n) z = z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, p.act_mul, h, ih]

/-- Coboundary on a peripheral loop implies zero translation on the
specified power. Only that loop needs to have a fixed point. -/
theorem twist_power (t : G) (r : ℕ)
    (triv : p.T (t ^ r) = 1)
    (periph : ∃ v, p.b t = p.T t v - v) : p.b (t ^ r) = 0 := by
  obtain ⟨v, hv⟩ := periph
  have h : p.act t (-v) = -v := by
    rw [act, hv, map_neg]
    abel
  have h' := p.single_period_pow t _ h r
  simpa [act, triv] using h'

theorem multiple (g : G) (triv : p.T g = 1) (l : ℕ) :
    p.b (g ^ l) = l • p.b g := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', p.cross, triv, one_apply_eq_self, ih, succ_nsmul, add_comm]

/-- Ramification need not be coprime to the twist order. -/
theorem ramified_twist [CharZero K] (t : G) (r l : ℕ) (hl : l ≠ 0)
    (triv : p.T (t ^ r) = 1)
    (periph : ∃ v, p.b (t ^ l) = p.T (t ^ l) v - v) : p.b (t ^ r) = 0 := by
  have swap : (t ^ l) ^ r = (t ^ r) ^ l := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have e := p.twist_power (t ^ l) r (by rw [swap, map_pow, triv, one_pow]) periph
  rw [swap, p.multiple _ triv, ← Nat.cast_smul_eq_nsmul K] at e
  exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hl)

/-- The affine kernel is normal, including for a nontrivial linear action. -/
def kernel : Subgroup G where
  carrier := {g | ∀ z, p.act g z = z}
  one_mem' := p.act_one
  mul_mem' := by
    intro a b ha hb z
    rw [p.act_mul, hb z, ha z]
  inv_mem' := by
    intro a ha z
    have h := p.act_inv a z
    rw [ha z] at h
    exact h

instance : (p.kernel).Normal where
  conj_mem := by
    intro a ha g z
    rw [p.act_mul, p.act_mul, ha _, ← p.act_mul, mul_inv_cancel, p.act_one]

theorem mem_kernel (g : G) : g ∈ p.kernel ↔ p.T g = 1 ∧ p.b g = 0 := by
  change (∀ z, p.act g z = z) ↔ _
  constructor
  · intro h
    have hzero : p.b g = 0 := by simpa [act] using h 0
    refine ⟨LinearMap.ext (fun z => ?_), hzero⟩
    simpa [act, hzero] using h z
  · rintro ⟨hT,hb⟩ z
    simp [act, hT, hb]

theorem normal_twists (s : Set G) (r : ℕ)
    (triv : ∀ t ∈ s, p.T (t ^ r) = 1)
    (periph : ∀ t ∈ s, ∃ v, p.b t = p.T t v - v) :
    Subgroup.normalClosure ((fun t => t ^ r) '' s) ≤ p.kernel := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨t, ht, rfl⟩
  exact (p.mem_kernel _).mpr ⟨triv t ht, p.twist_power _ _ (triv t ht) (periph t ht)⟩

/-- Normality of the kernel allows the representation and crossed homomorphism to descend
together through the quotient. -/
theorem quotient (N : Subgroup G) [N.Normal] (h : N ≤ p.kernel) :
    ∃ q : Period K (G ⧸ N) E,
      (∀ g : G, q.T ↑g = p.T g) ∧ (∀ g : G, q.b ↑g = p.b g) := by
  have hn : N ≤ p.T.ker := fun g hg => ((p.mem_kernel g).mp (h hg)).1
  let T' := QuotientGroup.lift N p.T hn
  have hT (g : G) : T' ↑g = p.T g := QuotientGroup.lift_mk N _ g
  have hs : Function.Surjective (QuotientGroup.mk : G → G ⧸ N) :=
    QuotientGroup.mk_surjective
  choose f hf using (show Function.Surjective (QuotientGroup.mk : G → G ⧸ N) from hs)
  let b' := fun x => p.b (f x)
  have hb (g : G) : b' ↑g = p.b g := by
    let a := f (g : G ⧸ N)
    have ha : g⁻¹ * a ∈ N := QuotientGroup.eq.mp (hf (g : G ⧸ N)).symm
    have hz := ((p.mem_kernel _).mp (h ha)).2
    have hb' := p.cross g (g⁻¹ * a)
    rw [mul_inv_cancel_left, hz, map_zero, add_zero] at hb'
    exact hb'
  have hc : ∀ x y : G ⧸ N, b' (x*y) = b' x + T' x (b' y) := by
    intro x y
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    change b' (↑(a*b) : G ⧸ N) = b' (↑a) + T' (↑a) (b' (↑b))
    rw [hb, hb, hb, hT, p.cross]
  exact ⟨⟨T', b', hc⟩, hT, hb⟩

/-- It suffices to prove vanishing on the twist quotient for the prescribed coefficient
system. -/
theorem principal_of_quotient (N : Subgroup G) [N.Normal] (h : N ≤ p.kernel)
    (vanish : ∀ q : Period K (G ⧸ N) E,
      (∀ g : G, q.T ↑g = p.T g) → q.Principal) : p.Principal := by
  obtain ⟨q, hT, hb⟩ := p.quotient N h
  obtain ⟨z, hz⟩ := vanish q hT
  exact ⟨z, fun g => by rw [← hb, hz, hT]⟩

end Period
end LeanK6.PeriodMaps
