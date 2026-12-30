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

public import LeanK6.Rigidity.PeriodMaps.Four
public import LeanK6.Rigidity.PeriodMaps.Adjoint
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5900
set_option synthInstance.maxHeartbeats 150000

/-! §§4.2 and 4.4. Passage of a period to the dual of a quotient.
The marking rotations can be nontrivial on the original uncut block.
Only the quotient block needs to have trivial linear markings. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module LinearMap

variable {k D E G : Type*} [Field k] [Group G] [AddCommGroup D] [Module k D]
  [AddCommGroup E] [Module k E] (p : Period k G E) (j : D →ₗ[k] E)

structure Through where
  period : Period k G D
  linear : ∀ g x, j (period.T g x) = p.T g (j x)
  reading : ∀ g, j (period.b g) = p.b g

theorem period_through (hj : Function.Injective j)
    (stable : ∀ g x, x ∈ range j → p.T g x ∈ range j)
    (supp : ∀ g, p.b g ∈ range j) : Nonempty (Through p j) := by
  obtain ⟨l, hl⟩ := j.exists_leftInverse_of_injective (ker_eq_bot.mpr hj)
  have inv {x} (h : x ∈ range j) : j (l x) = x := by
    obtain ⟨x, rfl⟩ := h
    rw [← comp_apply l, hl]
    rfl
  let a (g : G) := l.comp ((p.T g).comp j)
  have nat (g : G) (x : D) : j (a g x) = p.T g (j x) :=
    inv (stable g _ (mem_range_self j x))
  let ρ : G →* Module.End k D := {
    toFun := a
    map_one' := by
      apply LinearMap.ext
      intro x
      apply hj
      rw [nat, map_one, one_apply_eq_self, one_apply_eq_self]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      apply hj
      rw [nat, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, nat, nat] }
  have hρ (g : G) (x : D) : j (ρ g x) = p.T g (j x) := nat g x
  refine ⟨⟨⟨ρ, fun g => l (p.b g), ?_⟩, hρ, fun g => inv (supp g)⟩⟩
  intro g h
  apply hj
  rw [inv (supp (g*h)), p.cross, map_add, hρ, inv (supp g), inv (supp h)]

variable {r : ℕ} [NeZero r] (s : Set G) (gen : Subgroup.closure s = ⊤)
  (ord : ∀ g ∈ s, g ^ r = 1)

include gen ord in
theorem torsion_generate (F : G → Prop) (one : F 1)
    (mul : ∀ g h, F g → F h → F (g*h)) (on : ∀ g ∈ s, F g) (g : G) : F g := by
  have hg : g ∈ Subgroup.closure s := by rw [gen]; trivial
  suffices F g ∧ F g⁻¹ from this.1
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    have power (n : ℕ) : F (g ^ n) := by
      induction n with
      | zero => rwa [pow_zero]
      | succ n ih => rw [pow_succ]; exact mul _ _ ih (on g hg)
    have eq : g ^ (r-1) = g⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne r)), ord g hg]
    exact ⟨on g hg, eq ▸ power (r-1)⟩
  | one => exact ⟨one, by rwa [inv_one]⟩
  | mul g h _ _ x y => exact ⟨mul _ _ x.1 y.1, by rw [mul_inv_rev]; exact mul _ _ y.2 x.2⟩
  | inv g _ x => exact ⟨x.2, by rw [inv_inv]; exact x.1⟩

include gen ord in
theorem through_generators (hj : Function.Injective j)
    (stable : ∀ g ∈ s, ∀ x : D, p.T g⁻¹ (j x) ∈ range j)
    (supp : ∀ g ∈ s, ∃ x : D, p.b g = j x - p.T g (j x)) : Nonempty (Through p j) := by
  have inv (g : G) : ∀ x ∈ range j, p.T g⁻¹ x ∈ range j := by
    refine torsion_generate s gen ord (fun h => ∀ x ∈ range j, p.T h⁻¹ x ∈ range j)
      ?_ ?_ ?_ g
    · intro x hx
      rwa [inv_one, map_one, one_apply_eq_self]
    · intro g h h₁ h₂ x hx
      rw [mul_inv_rev, map_mul, mul_apply_eq_comp]
      exact h₂ _ (h₁ x hx)
    · rintro g hg _ ⟨x, rfl⟩
      exact stable g hg x
  have h (g : G) : ∀ x ∈ range j, p.T g x ∈ range j := by
    simpa only [inv_inv] using inv g⁻¹
  apply period_through p j hj h
  refine torsion_generate s gen ord (fun g => p.b g ∈ range j) ?_ ?_ ?_
  · rw [p.b_one]
    exact zero_mem _
  · intro g g' h₁ h₂
    rw [p.cross]
    exact add_mem h₁ (h _ _ h₂)
  · intro g hg
    obtain ⟨x,hx⟩ := supp g hg
    rw [hx]
    exact sub_mem (mem_range_self j x) (h _ _ (mem_range_self j x))

section Quotient
variable {X C : Type*} [AddCommGroup X] [Module k X] [AddCommGroup C] [Module k C]
  (a : X →ₗ[k] C)

def uncutMap : Dual k (range a) →ₗ[k] Dual k X := a.rangeRestrict.dualMap

theorem uncutMap_injective : Function.Injective (uncutMap a) :=
  dualMap_injective_of_surjective (range_eq_top.mp (range_rangeRestrict a))

theorem uncutMap_apply (φ : Dual k (range a)) (x : X) :
    uncutMap a φ x = φ (a.rangeRestrict x) := rfl

theorem uncutMap_full (φ : Dual k C) :
    uncutMap a (φ.comp (range a).subtype) = φ.comp a := rfl

theorem uncutMap_ext (φ : Dual k (range a)) :
    ∃ ψ : Dual k C, φ = ψ.comp (range a).subtype := by
  obtain ⟨ψ, h⟩ := dualMap_surjective_of_injective (range a).subtype_injective φ
  exact ⟨ψ, h.symm⟩

theorem uncutMap_mem (φ : Dual k C) : φ.comp a ∈ range (uncutMap a) :=
  ⟨φ.comp (range a).subtype, rfl⟩

end Quotient
end LeanK6.PeriodMaps.Canonical
