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

public import LeanK6.LinkInvariants.FramingMotion.Exchange
public import LeanK6.LinkInvariants.FramingMotion.Neighborhood

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Function Filter Topology

variable {A C : Type*}

def relativeCharge (σ : Equiv.Perm A) (y z X Y : A → ℝ) (v : A) : ℤ :=
  if up σ Y (σ.symm v) = up σ Y v then 0 else
    (if up σ Y v then 1 else -1) * positive (gap σ X Y v * gap σ z y v)

variable {σ : Equiv.Perm A} {X Y Z y z : A → ℝ} {v i j : A} {t h : ℝ}

theorem relativeCharge_self (σ : Equiv.Perm A) (x y z : A → ℝ) (v : A) :
    relativeCharge σ y z x y v = charge σ x y z v := rfl

theorem incident_gap (hi : Incident σ v i j) :
    gap σ X Y v * gap σ z y v =
      (edgeSlope σ X Y j - edgeSlope σ X Y i) * (edgeSlope σ z y j - edgeSlope σ z y i) := by
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold gap <;> ring

theorem relativeCharge_birth (y z : A → ℝ) (a : AtMove σ X Y Z t (.birth v i j)) :
    relativeCharge σ y z X Y v = if edgeSlope σ z y i < edgeSlope σ z y j then 1 else 0 := by
  cases a with
  | birth v i j e hi hl hr ho =>
    have hp := incident_gap (X := X) (Y := Y) (y := y) (z := z) hi
    have he : Y (σ (σ.symm v)) = t := by rw [σ.apply_symm_apply,e]
    have ha : up σ Y (σ.symm v) = false ∧ up σ Y v = true := by
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hl.up_end he,hr.up_start e⟩
      · exact ⟨hr.up_end he,hl.up_start e⟩
    simp [relativeCharge,ha.1,ha.2,hp,positive,mul_pos_iff_of_pos_left (sub_pos.mpr ho)]

theorem relativeCharge_death (y z : A → ℝ) (a : AtMove σ X Y Z t (.death v i j)) :
    relativeCharge σ y z X Y v = if edgeSlope σ z y j < edgeSlope σ z y i then -1 else 0 := by
  cases a with
  | death v i j e hi hl hr ho =>
    have hp := incident_gap (X := X) (Y := Y) (y := y) (z := z) hi.symm
    have he : Y (σ (σ.symm v)) = t := by rw [σ.apply_symm_apply,e]
    have ha : up σ Y (σ.symm v) = true ∧ up σ Y v = false := by
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hl.up_end he,hr.up_start e⟩
      · exact ⟨hr.up_end he,hl.up_start e⟩
    simp [relativeCharge,ha.1,ha.2,hp,positive,mul_pos_iff_of_pos_left (sub_pos.mpr ho),apply_ite]

theorem relativeCharge_pass (y z : A → ℝ) (a : AtMove σ X Y Z t (.pass v i j)) :
    relativeCharge σ y z X Y v = 0 := by
  cases a with
  | pass v i j e hi hl hr =>
    have hu := hi.up_pass e hl hr
    unfold relativeCharge
    apply ite_eq_left
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hu
    · exact hu.symm

theorem incident_level (z : A → ℝ) (hy : y (σ.symm v) ≠ y v) (hi : Incident σ v i j) :
    edgeAt σ z y i (y v) = edgeAt σ z y j (y v) := by
  have h : edgeAt σ z y (σ.symm v) (y v) = z v := by
    unfold edgeAt
    rw [σ.apply_symm_apply]
    exact xAt_second _ _ _ _ hy
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [h,edgeAt_first]

theorem relativeCharge_birth_at (z : A → ℝ) (a : AtMove σ X Y Z t (.birth v i j))
    (hy : y (σ.symm v) ≠ y v) (hh : y v < h) :
    relativeCharge σ y z X Y v = if edgeAt σ z y i h < edgeAt σ z y j h then 1 else 0 := by
  rw [relativeCharge_birth y z a]
  cases a with
  | birth v i j e hi hl hr ho =>
    have he := incident_level z hy hi
    have hf : edgeAt σ z y i h < edgeAt σ z y j h ↔
        edgeSlope σ z y i < edgeSlope σ z y j := by
      refine ⟨fun lt => ?_,fun hs => lt_after he hs hh⟩
      by_contra! hs
      rw [edge_shift σ z y i (y v) h,edge_shift σ z y j (y v) h,he] at lt
      exact not_lt.mpr (add_le_add_right (mul_le_mul_of_nonneg_right hs
        (sub_nonneg.mpr hh.le)) _) lt
    simp only [hf]

theorem relativeCharge_death_at (z : A → ℝ) (a : AtMove σ X Y Z t (.death v i j))
    (hy : y (σ.symm v) ≠ y v) (hh : h < y v) :
    relativeCharge σ y z X Y v = if edgeAt σ z y i h < edgeAt σ z y j h then -1 else 0 := by
  rw [relativeCharge_death y z a]
  cases a with
  | death v i j e hi hl hr ho =>
    have he := incident_level z hy hi
    have hf : edgeAt σ z y i h < edgeAt σ z y j h ↔
        edgeSlope σ z y j < edgeSlope σ z y i := by
      refine ⟨fun lt => ?_,fun hs => lt_before he hs hh⟩
      by_contra! hs
      rw [edge_shift σ z y i (y v) h,edge_shift σ z y j (y v) h,he] at lt
      exact not_lt.mpr (add_le_add_right (mul_le_mul_of_nonpos_right hs
        (sub_nonpos.mpr hh.le)) _) lt
    simp only [hf]

variable {n : ℕ} [NeZero n] {V W U : C → Fin n → E3} {c : C}

theorem relativeTurn_eq (hs : Stable (V c) (U c)) (k : Fin n) :
    relativeTurn (V c) (U c) k =
      relativeCharge (cycle C n) (yCoord V) (zCoord V) (xCoord U) (yCoord U) (c,k) := by
  rw [relativeTurn,(hs.edge k).sign_eq]
  simp only [hs.extremum k,extremum_iff_up hs.noFlat,sign,← up_iff_velocity,
    relativeCharge,gap,cycle_pred,slopeGap_x,slopeGap_z,ne_eq,ite_not]

def localCorrection (V U B : C → Fin n → E3) (c : C) : ℤ :=
  correction (roundedDirection (U c)) (roundedField (B c)) +
    ∑ k, relativeCharge (cycle C n) (yCoord V) (zCoord V) (xCoord U) (yCoord U) (c,k)

theorem localCorrection_eq {B : C → Fin n → E3} (hs : Stable (V c) (U c)) :
    localCorrection V U B c = localNumber (V c) (U c) (B c) := by
  simp only [localCorrection,localNumber,relativeTurn_eq hs]

theorem localCorrection_constant (hf : NoFlat (V c))
    (ht : ∀ t, LinearIndependent ℝ ![roundedDirection (V c) t,roundedField (W c) t]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B A' B' : C → Fin n → E3,
      dist (A c) (V c) < δ → dist (B c) (W c) < δ →
      dist (A' c) (V c) < δ → dist (B' c) (W c) < δ →
      ProjectedRegular (A c) → ProjectedRegular (A' c) →
      localCorrection V A B c = localCorrection V A' B' c := by
  obtain ⟨δ,hδ,hd⟩ := local_constant hf ht
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp (eventually_stable hf)
  refine ⟨min δ ε,lt_min hδ hε,fun A B A' B' ha hb ha' hb' hr hr' => ?_⟩
  rw [localCorrection_eq (hs (lt_min_iff.mp ha).2),localCorrection_eq (hs (lt_min_iff.mp ha').2)]
  exact hd _ _ _ _ (lt_min_iff.mp ha).1 (lt_min_iff.mp hb).1 (lt_min_iff.mp ha').1
    (lt_min_iff.mp hb').1 hr hr'

end LeanK6.Divisibility.FramingMotion
