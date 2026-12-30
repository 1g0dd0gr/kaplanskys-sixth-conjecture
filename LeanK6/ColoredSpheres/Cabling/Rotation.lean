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

public import LeanK6.ColoredSpheres.Cabling.FourGroup

@[expose] public section

/-! §4.2. The marking rotation of the four-pointed sphere. The outer
boundary of the disk is one of the four marks, so moving every mark to
the next one gives an endomorphism of the group of three ordered marks
in a disk. Its values on the twists determine it. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Four

/-- Central elements of order dividing r. -/
def centralTorsion (G : Type*) [Group G] (r : ℕ) : Subgroup G where
  carrier := {x | (∀ y, Commute x y) ∧ x ^ r = 1}
  one_mem' := ⟨fun y => Commute.one_left y,one_pow r⟩
  mul_mem' := fun {x y} hx hy => ⟨fun z => (hx.1 z).mul_left (hy.1 z),by
    rw [(hx.1 y).mul_pow,hx.2,hy.2,one_mul]⟩
  inv_mem' := fun {x} hx => ⟨fun z => (hx.1 z).inv_left,by rw [inv_pow,hx.2,inv_one]⟩

variable (r : ℕ)

theorem fourTurn_mem (j : Fin 4) : fourTurn r j ∈ centralTorsion (Twisted 3 r) r :=
  ⟨fourTurn_commute r j,fourTurn_power r j⟩

theorem three_mem {a b : ℕ} (h : (a = 0 ∧ b = 3) ∨ b = a+1) (hb : b ≤ 3) :
    geo r 3 a b ∈ centralTorsion (Twisted 3 r) r := by
  apply inv_mem_iff.mp
  rcases h with ⟨rfl,rfl⟩|rfl
  · have h := fourTurn_mem r 3
    rwa [fourTurn,ite_eq_left (show ((3 : Fin 4)).val = 3 from rfl)] at h
  · have h := fourTurn_mem r ⟨a,by omega⟩
    rwa [fourTurn,ite_eq_right (show ¬ a = 3 by omega)] at h

/-- §4.2. The cyclic change of the four markings. -/
theorem exists_turning [NeZero r] : ∃ θ : Twisted 3 r →* Twisted 3 r,
    θ (geo r 3 0 1) = geo r 3 0 3 ∧ θ (geo r 3 1 2) = geo r 3 0 1 ∧
    θ (geo r 3 2 3) = geo r 3 1 2 ∧ θ (geo r 3 0 3) = geo r 3 2 3 ∧
    θ (geo r 3 0 2) = geo r 3 1 3 ∧ θ (geo r 3 1 3) = geo r 3 0 2 := by
  let shift : Fin 4 → Fin 4 := ![3,0,1,2]
  obtain ⟨u,hu⟩ := exists_frames r (fun j => fourTurn r (shift j)) (fun j => fourTurn_power r _)
    (fun i j => fourTurn_commute r _ _)
  have center (t : Frames r 4) : u t ∈ Subgroup.center (Twisted 3 r) := by
    have le : ⊤ ≤ (Subgroup.center (Twisted 3 r)).comap u := by
      rw [← Four.turns_generate r 4,Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      change u (turn r i) ∈ Subgroup.center _
      rw [hu,Subgroup.mem_center_iff]
      exact fun g => (fourTurn_commute r _ g).symm
    exact le (Subgroup.mem_top t)
  have m₀₁ := three_mem r (a := 0) (b := 1) (Or.inr rfl) (by omega)
  have m₁₂ := three_mem r (a := 1) (b := 2) (Or.inr rfl) (by omega)
  have m₂₃ := three_mem r (a := 2) (b := 3) (Or.inr rfl) (by omega)
  have m₀₃ := three_mem r (a := 0) (b := 3) (Or.inl ⟨rfl,rfl⟩) (by omega)
  have ez := four_zero (r := r)
  have eo := four_one (r := r)
  let c : Twisted 3 r := geo r 3 2 3 * geo r 3 1 2 * (geo r 3 0 3)⁻¹ * (geo r 3 0 1)⁻¹
  have hc : c ∈ centralTorsion (Twisted 3 r) r :=
    mul_mem (mul_mem (mul_mem m₂₃ m₁₂) (inv_mem m₀₃)) (inv_mem m₀₁)
  let x : Twisted 3 r := fourGroup r (one r)
  let y : Twisted 3 r := fourGroup r (zero r) * c
  have hx : x ^ r = 1 := by
    rw [← map_pow]
    refine (congrArg _ (?_ : one r ^ r = 1)).trans (map_one _)
    exact Prod.ext (b_power r) (one_pow r)
  have hy : y ^ r = 1 := by
    rw [((hc.1 _).symm).mul_pow,hc.2,mul_one,← map_pow]
    refine (congrArg _ (?_ : zero r ^ r = 1)).trans (map_one _)
    exact Prod.ext (a_power r) (one_pow r)
  have hxy : (x*y) ^ r = 1 := by
    rw [← mul_assoc,((hc.1 _).symm).mul_pow,hc.2,mul_one,← map_mul,← map_pow]
    refine (congrArg _ (?_ : (one r * zero r) ^ r = 1)).trans (map_one _)
    refine Prod.ext ?_ (show ((1 : Frames r 4) * 1) ^ r = 1 by rw [mul_one,one_pow])
    rw [Prod.pow_fst]
    change (Four.b r * Four.a r) ^ r = 1
    have e : Four.b r * Four.a r = (Four.a r)⁻¹*(Four.a r*Four.b r)*(Four.a r)⁻¹⁻¹ := by
      rw [inv_mul_cancel_left,inv_inv]
    rw [e,conj_pow,ab_power,mul_one,mul_inv_cancel]
  obtain ⟨f,fx,fy,-,fu⟩ := lift_lantern r x y (x*y)⁻¹ u center 1
    (by rw [mul_inv_cancel,map_one]) hx hy (by rw [inv_pow,hxy,inv_one])
  let θ : Twisted 3 r →* Twisted 3 r := f.comp (fourGroup r).symm.toMonoidHom
  have at' (g : Framed r) : θ (fourGroup r g) = f g :=
    congrArg f ((fourGroup r).symm_apply_apply g)
  have rot (j : Fin 4) : θ (fourTurn r j) = fourTurn r (shift j) := by
    rw [← four_rotation,at',rotation,fu,hu]
  have inv {g h : Twisted 3 r} (e : θ g⁻¹ = h⁻¹) : θ g = h := by
    rw [map_inv] at e; exact inv_injective e
  have h₀₁ : θ (geo r 3 0 1) = geo r 3 0 3 := inv (rot 0)
  have h₁₂ : θ (geo r 3 1 2) = geo r 3 0 1 := inv (rot 1)
  have h₂₃ : θ (geo r 3 2 3) = geo r 3 1 2 := inv (rot 2)
  have h₀₃ : θ (geo r 3 0 3) = geo r 3 2 3 := inv (rot 3)
  refine ⟨θ,h₀₁,h₁₂,h₂₃,h₀₃,?_,?_⟩
  · have h : θ (fourGroup r (one r)) = y := (at' _).trans fy
    rw [eo,map_mul,map_mul,map_inv,map_inv,h₀₁,h₁₂,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul] at h
    rw [h]
    change fourGroup r (zero r) * (geo r 3 2 3 * geo r 3 1 2 * (geo r 3 0 3)⁻¹ * (geo r 3 0 1)⁻¹) *
      geo r 3 0 1 * geo r 3 0 3 = _
    rw [ez,← mul_assoc,← mul_assoc,← mul_assoc]
    simp only [inv_mul_cancel_right]
  · have h : θ (fourGroup r (zero r)) = x := (at' _).trans fx
    rw [ez,map_mul,map_mul,map_inv,map_inv,h₁₂,h₂₃,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul] at h
    rw [h]
    change fourGroup r (one r) * geo r 3 1 2 * geo r 3 0 1 = _
    rw [eo]
    simp only [inv_mul_cancel_right]

/-- The rotation of the markings as an endomorphism of the group. -/
def turnFour [NeZero r] : Twisted 3 r →* Twisted 3 r := (exists_turning r).choose

variable [NeZero r]

theorem turn_first : turnFour r (geo r 3 0 1) = geo r 3 0 3 := (exists_turning r).choose_spec.1
theorem turn_second : turnFour r (geo r 3 1 2) = geo r 3 0 1 := (exists_turning r).choose_spec.2.1
theorem turn_third : turnFour r (geo r 3 2 3) = geo r 3 1 2 := (exists_turning r).choose_spec.2.2.1
theorem turn_outer : turnFour r (geo r 3 0 3) = geo r 3 2 3 := (exists_turning r).choose_spec.2.2.2.1
theorem turn_left : turnFour r (geo r 3 0 2) = geo r 3 1 3 := (exists_turning r).choose_spec.2.2.2.2.1
theorem turn_right : turnFour r (geo r 3 1 3) = geo r 3 0 2 := (exists_turning r).choose_spec.2.2.2.2.2

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
