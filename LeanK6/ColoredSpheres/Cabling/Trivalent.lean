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
public import LeanK6.Rigidity.PeriodMaps.Gerbe

@[expose] public section

set_option autoImplicit false

/-! §4.5. The three-pointed sphere is rigid, and its group consists of the
rotations of the three marks. In terms of the disk with two marks, these
are the turns of the two frames and the full twist. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Four
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

def crossLetter (i : ℕ) : Multiplicative ℤ := if i = 0 then Multiplicative.ofAdd 1 else 1

theorem crossLetters : Relations 2 crossLetter where
  small i h := by rw [crossLetter,ite_eq_right (by omega)]
  far _ _ _ := mul_comm _ _
  three i h := by omega

/-- The number of crossings of two strands. -/
def crossings : Disk 2 →* Multiplicative ℤ := crossLetters.lift

theorem crossings_gen : crossings (gen 2 0) = Multiplicative.ofAdd 1 := Relations.lift_gen _ _

theorem crossings_even {b : Disk 2} (h : b ∈ ordered 2) : ∃ k : ℤ, (crossings b).toAdd = 2*k := by
  have le : ordered 2 ≤ (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).comap crossings := by
    rw [← Chords.ordinary_generation,Subgroup.closure_le]
    rintro _ ⟨i,t,ht,rfl⟩
    obtain rfl : i = 0 := by omega
    obtain rfl : t = 0 := by omega
    refine ⟨1,?_⟩
    rw [chord_over (by omega)]
    change _ = crossings ((over 2 0 0)⁻¹ * gen 2 0 ^ 2 * over 2 0 0)
    rw [map_mul,map_mul,map_inv,map_pow,crossings_gen,mul_comm _ (crossings (over 2 0 0)),
      mul_inv_cancel_left]
    rfl
  obtain ⟨k,hk⟩ := le h
  refine ⟨k,?_⟩
  change (Multiplicative.ofAdd (2 : ℤ)) ^ k = crossings b at hk
  rw [← hk,toAdd_zpow,toAdd_ofAdd,smul_eq_mul,mul_comm]

/-- The number of full turns of two strands. -/
def fullTurns : ordered 2 →* Multiplicative ℤ where
  toFun b := Multiplicative.ofAdd ((crossings b.val).toAdd/2)
  map_one' := by
    change Multiplicative.ofAdd ((crossings 1).toAdd/2) = 1
    rw [map_one]
    rfl
  map_mul' a b := by
    obtain ⟨k,hk⟩ := crossings_even a.property
    obtain ⟨l,hl⟩ := crossings_even b.property
    change Multiplicative.ofAdd ((crossings (a.val*b.val)).toAdd/2) = _
    rw [map_mul,toAdd_mul,hk,hl,← ofAdd_add]
    congr 1
    omega

theorem fullTurns_square : fullTurns ⟨gen 2 0 ^ 2,gen_sq 0⟩ = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd ((crossings (gen 2 0 ^ 2)).toAdd/2) = _
  rw [map_pow,crossings_gen]
  rfl

variable (r : ℕ)

def castRoot : Multiplicative ℤ →* Root r := AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod r))

theorem castRoot_one : castRoot r (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (Int.cast_one (R := ZMod r))

/-- The rotations of the two marks in the disk and of its outside. -/
def threeMotion : Motion 2 →* Frames r 3 where
  toFun x := ![castRoot r ((x.2 0)⁻¹ * (fullTurns x.1)⁻¹),castRoot r ((x.2 1)⁻¹ * (fullTurns x.1)⁻¹),
    castRoot r (fullTurns x.1)]
  map_one' := by
    funext k
    fin_cases k
    · exact map_one (castRoot r)
    · exact map_one (castRoot r)
    · exact map_one (castRoot r)
  map_mul' x y := by
    funext k
    fin_cases k
    · change castRoot r ((x.2 0*y.2 0)⁻¹ * (fullTurns (x.1*y.1))⁻¹) = castRoot r _ * castRoot r _
      rw [← map_mul,map_mul fullTurns,mul_inv,mul_inv,mul_mul_mul_comm]
    · change castRoot r ((x.2 1*y.2 1)⁻¹ * (fullTurns (x.1*y.1))⁻¹) = castRoot r _ * castRoot r _
      rw [← map_mul,map_mul fullTurns,mul_inv,mul_inv,mul_mul_mul_comm]
    · change castRoot r (fullTurns (x.1*y.1)) = castRoot r _ * castRoot r _
      rw [← map_mul,map_mul fullTurns]

def toThree : Twisted 2 r →* Frames r 3 :=
  Twisted.lift (threeMotion r) fun _ _ => frame_power r _

def threeTwist (k : Fin 3) : Twisted 2 r :=
  if k.val = 0 then geo r 2 0 1 else if k.val = 1 then geo r 2 1 2 else geo r 2 0 2

theorem toThree_twist (k : Fin 3) : toThree r (threeTwist r k) = turn r k := by
  have single (a : ℕ) : fullTurns ⟨twist 2 a (a+1-a),twist_pure _ _ _⟩ = 1 := by
    have e : (⟨twist 2 a (a+1-a),twist_pure _ _ _⟩ : ordered 2) = 1 := by
      apply Subtype.ext
      change twist 2 a (a+1-a) = 1
      rw [Nat.add_sub_cancel_left]
      simp only [twist,under,over,mul_one]
    rw [e,map_one]
  have full : fullTurns ⟨twist 2 0 (2-0),twist_pure _ _ _⟩ = Multiplicative.ofAdd 1 := by
    rw [← fullTurns_square]
    exact congrArg fullTurns (Subtype.ext (twist_two 2 0))
  have value (a b : ℕ) : toThree r (geo r 2 a b) =
      ![castRoot r ((span 2 a b 0)⁻¹ * (fullTurns ⟨twist 2 a (b-a),twist_pure _ _ _⟩)⁻¹),
        castRoot r ((span 2 a b 1)⁻¹ * (fullTurns ⟨twist 2 a (b-a),twist_pure _ _ _⟩)⁻¹),
        castRoot r (fullTurns ⟨twist 2 a (b-a),twist_pure _ _ _⟩)] := rfl
  fin_cases k
  · change toThree r (geo r 2 0 (0+1)) = _
    rw [value,single]
    funext j
    fin_cases j
    · exact castRoot_one r
    · exact map_one (castRoot r)
    · exact map_one (castRoot r)
  · change toThree r (geo r 2 1 (1+1)) = _
    rw [value,single]
    funext j
    fin_cases j
    · exact map_one (castRoot r)
    · exact castRoot_one r
    · exact map_one (castRoot r)
  · change toThree r (geo r 2 0 2) = _
    rw [value,full]
    funext j
    fin_cases j
    · exact map_one (castRoot r)
    · exact map_one (castRoot r)
    · exact castRoot_one r

theorem threeTwist_power (k : Fin 3) : threeTwist r k ^ r = 1 := by
  unfold threeTwist
  split_ifs
  · exact geo_power (by omega) (by omega)
  · exact geo_power (by omega) (by omega)
  · exact geo_power (by omega) (by omega)

theorem threeTwist_commute (j k : Fin 3) : Commute (threeTwist r j) (threeTwist r k) := by
  have full (a b : ℕ) (hb : b ≤ 2) : Commute (geo r 2 0 2) (geo r 2 a b) :=
    geo_commute (by omega) le_rfl (Or.inl ⟨Nat.zero_le _,hb⟩)
  have apart : Commute (geo r 2 0 1) (geo r 2 1 2) :=
    geo_commute (by omega) (by omega) (Or.inr le_rfl)
  unfold threeTwist
  split_ifs
  all_goals first
    | exact Commute.refl _
    | exact apart
    | exact apart.symm
    | exact full _ _ (by omega)
    | exact (full _ _ (by omega)).symm

/-- The group of the disk with two marks. -/
theorem exists_three [NeZero r] : Nonempty (Twisted 2 r ≃* Frames r 3) := by
  obtain ⟨u,hu⟩ := exists_frames r (threeTwist r) (threeTwist_power r) (threeTwist_commute r)
  refine ⟨MonoidHom.toMulEquiv (toThree r) u ?_ ?_⟩
  · apply hom_ext
    intro a b hab hb
    have key (k : Fin 3) : u (toThree r (threeTwist r k)) = threeTwist r k := by
      rw [toThree_twist,hu]
    have cases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact key 0
    · exact key 1
    · exact key 2
  · apply MonoidHom.eq_of_eqOn_dense (Four.turns_generate r 3)
    rintro _ ⟨k,rfl⟩
    change toThree r (u (turn r k)) = turn r k
    rw [hu,toThree_twist]

def framesThree : Frames r 3 ≃* Node.Three (Root r) where
  toFun z := (z 0,z 1,z 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv z := by
    funext k
    fin_cases k <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem trivalent_group [NeZero r] : Nonempty (Twisted 2 r ≃* Node.Three (Root r)) := by
  obtain ⟨e⟩ := exists_three r
  exact ⟨e.trans (framesThree r)⟩

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
