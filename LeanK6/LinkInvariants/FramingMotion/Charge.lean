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

public import LeanK6.LinkInvariants.FramingMotion.Slopes
public import LeanK6.LinkInvariants.GeneralPosition.GeometricWrithe

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Function

variable {A C : Type*}

def gap (σ : Equiv.Perm A) (x y : A → ℝ) (v : A) : ℝ :=
  edgeSlope σ x y v - edgeSlope σ x y (σ.symm v)

def charge (σ : Equiv.Perm A) (x y z : A → ℝ) (v : A) : ℤ :=
  if up σ y (σ.symm v) = up σ y v then 0 else
    (if up σ y v then 1 else -1) * positive (gap σ x y v * gap σ z y v)

variable {σ : Equiv.Perm A} {x y z X : A → ℝ} {v i j : A} {t : ℝ}

theorem gap_product (hi : Incident σ v i j) :
    gap σ x y v * gap σ z y v =
      (edgeSlope σ x y j - edgeSlope σ x y i) * (edgeSlope σ z y j - edgeSlope σ z y i) := by
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold gap <;> ring

theorem charge_birth (h : AtMove σ x y z t (.birth v i j)) :
    charge σ x y z v = if edgeSlope σ z y i < edgeSlope σ z y j then 1 else 0 := by
  cases h with
  | birth v i j e hi hl hr ho =>
    have hp := gap_product (x := x) (y := y) (z := z) hi
    have he : y (σ (σ.symm v)) = t := by rw [σ.apply_symm_apply,e]
    have ha : up σ y (σ.symm v) = false ∧ up σ y v = true := by
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hl.up_end he,hr.up_start e⟩
      · exact ⟨hr.up_end he,hl.up_start e⟩
    simp [charge,ha.1,ha.2,hp,positive,mul_pos_iff_of_pos_left (sub_pos.mpr ho)]

theorem charge_death (h : AtMove σ x y z t (.death v i j)) :
    charge σ x y z v = if edgeSlope σ z y j < edgeSlope σ z y i then -1 else 0 := by
  cases h with
  | death v i j e hi hl hr ho =>
    have hp := gap_product (x := x) (y := y) (z := z) hi
    have he : y (σ (σ.symm v)) = t := by rw [σ.apply_symm_apply,e]
    have ha : up σ y (σ.symm v) = true ∧ up σ y v = false := by
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hl.up_end he,hr.up_start e⟩
      · exact ⟨hr.up_end he,hl.up_start e⟩
    have hp' : gap σ x y v * gap σ z y v =
        (edgeSlope σ x y i - edgeSlope σ x y j) * (edgeSlope σ z y i - edgeSlope σ z y j) :=
      hp.trans (by ring)
    simp [charge,ha.1,ha.2,hp',positive,mul_pos_iff_of_pos_left (sub_pos.mpr ho),apply_ite]

theorem charge_pass (h : AtMove σ x y z t (.pass v i j)) : charge σ x y z v = 0 := by
  cases h with
  | pass v i j e hi hl hr =>
    have hu := hi.up_pass e hl hr
    unfold charge
    apply ite_eq_left
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hu
    · exact hu.symm

variable {n : ℕ} [NeZero n] {V : C → Fin n → E3}

theorem cycle_pred (c : C) (k : Fin n) : (cycle C n).symm (c,k) = (c,k-1) := by
  apply (cycle C n).injective
  rw [Equiv.apply_symm_apply,cycle_apply,sub_add_cancel]

theorem up_iff_velocity (V : C → Fin n → E3) (c : C) (k : Fin n) :
    up (cycle C n) (yCoord V) (c,k) = true ↔ 0 < velocity (V c) k 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [up,decide_eq_true_iff]
  simp [yCoord,velocity,edgeVector,mul_pos_iff_of_pos_left hn]

theorem extremum_iff_up {c : C} (hf : NoFlat (V c)) (k : Fin n) :
    extremum (V c) k ↔
      up (cycle C n) (yCoord V) (c,k-1) ≠ up (cycle C n) (yCoord V) (c,k) := by
  have h (i : Fin n) : up (cycle C n) (yCoord V) (c,i) = false ↔ velocity (V c) i 1 < 0 := by
    rw [← Bool.not_eq_true,up_iff_velocity,not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left (hf.ne _))
  rw [extremum,mul_neg_iff,← up_iff_velocity,← up_iff_velocity,← h,← h]
  cases up (cycle C n) (yCoord V) (c,k-1) <;>
    cases up (cycle C n) (yCoord V) (c,k) <;> simp

theorem turn_eq_charge {c : C} (hf : NoFlat (V c)) (k : Fin n) :
    turn (V c) k = charge (cycle C n) (xCoord V) (yCoord V) (zCoord V) (c,k) := by
  simp only [turn_slope hf,extremum_iff_up hf,sign,← up_iff_velocity,
    charge,gap,cycle_pred,slopeGap_x,slopeGap_z,ne_eq,ite_not]

variable {U G : unitInterval → C → Fin n → E3} {s r : unitInterval}

theorem change_charges (c : C) (hv : Continuous fun u => U u c) (hw : Continuous fun u => G u c)
    (ht : ∀ u t, LinearIndependent ℝ ![roundedDirection (U u c) t,roundedField (G u c) t])
    (hy : ∀ u, yCoord (U u) = yCoord (U s)) (hz : ∀ u, zCoord (U u) = zCoord (U s))
    (hr : xyRegular (U s)) (hs : xyRegular (U r)) (hn : 3 ≤ n) :
    correction (roundedDirection (U r c)) (roundedField (G r c)) -
    correction (roundedDirection (U s c)) (roundedField (G s c)) =
      ∑ k, (charge (cycle C n) (xCoord (U s)) (yCoord (U s)) (zCoord (U s)) (c,k) -
        charge (cycle C n) (xCoord (U r)) (yCoord (U s)) (zCoord (U s)) (c,k)) := by
  have hf := noFlat_xyRegular hr hn c
  have hg := noFlat_xyRegular hs hn c
  have he := (rounded_motion hv hw ht).change_fixed_yz (s := s) (r := r)
    (fun u => direction_of_fixed (v := U u c) (w := U s c) (j := 1)
      (fun k => congrFun (hy u) (c,k)))
    (fun u => direction_of_fixed (v := U u c) (w := U s c) (j := 2)
      (fun k => congrFun (hz u) (c,k))) rfl rfl (hr.projected hn c) (hs.projected hn c) hf hg
  simpa only [turn_eq_charge hf,turn_eq_charge hg,hy r,hz r] using he

end LeanK6.Divisibility.FramingMotion
