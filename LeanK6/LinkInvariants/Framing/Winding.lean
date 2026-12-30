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

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open Function Set

def logTurn (k : ℤ) : ℂ := k * (2 * Real.pi * Complex.I)

@[simp] theorem exp_logTurn (k : ℤ) : Complex.exp (logTurn k) = 1 :=
  Complex.exp_int_mul_two_pi_mul_I k

theorem logTurn_injective : Injective logTurn := by
  intro k j h
  have hr : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact_mod_cast mul_right_cancel₀ hr h

theorem log_lift {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {z : X → ℂ} (hz : Continuous z) (hne : ∀ x, z x ≠ 0) :
    ∃ p : X → ℂ, Continuous p ∧ ∀ x, Complex.exp (p x) = z x := by
  let x := Classical.arbitrary X
  obtain ⟨p, ⟨_, hp⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨z, hz⟩
      (a₀ := x) (Complex.exp_log (hne x)) hne
  exact ⟨p, p.continuous, fun y => congrFun hp y⟩

theorem log_difference {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {p q : X → ℂ} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ x, Complex.exp (p x) = Complex.exp (q x)) :
    ∃ k : ℤ, ∀ x, p x = q x + logTurn k := by
  let x := Classical.arbitrary X
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h x)
  refine ⟨k, congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hp
    (hq.add (continuous_const (y := logTurn k))) ?_ x hk)⟩
  funext y
  apply Subtype.ext
  change Complex.exp (p y) = Complex.exp (q y + logTurn k)
  rw [h, Complex.exp_add, exp_logTurn, mul_one]

def HasWinding (z : ℝ → ℂ) (k : ℤ) : Prop :=
  ∃ p : ℝ → ℂ, Continuous p ∧ (∀ t, Complex.exp (p t) = z t) ∧
    ∀ t, p (t + 1) = p t + logTurn k

variable {z : ℝ → ℂ} {k j : ℤ}

theorem exists_winding (hz : Continuous z) (hp : Periodic z 1) (hne : ∀ t, z t ≠ 0) :
    ∃ k, HasWinding z k := by
  obtain ⟨p, hc, he⟩ := log_lift hz hne
  obtain ⟨k, hk⟩ := log_difference (p := fun t : ℝ => p (t + 1))
    (hc.comp (continuous_id.add continuous_const)) hc (by intro t; rw [he, he, hp])
  exact ⟨k, p, hc, he, hk⟩

theorem HasWinding.unique (hk : HasWinding z k) (hj : HasWinding z j) : k = j := by
  obtain ⟨p, hp, he, hpk⟩ := hk
  obtain ⟨q, hq, hf, hqj⟩ := hj
  obtain ⟨m, hm⟩ := log_difference hp hq (fun t => (he t).trans (hf t).symm)
  have h := hpk 0
  rw [hm, hm, hqj, add_right_comm (q 0) (logTurn j)] at h
  exact logTurn_injective (add_left_cancel h.symm)

def winding (z : ℝ → ℂ) : ℤ := by
  classical
  exact if h : ∃ k, HasWinding z k then h.choose else 0

theorem HasWinding.winding_eq (hk : HasWinding z k) : winding z = k := by
  have h : ∃ k, HasWinding z k := ⟨_, hk⟩
  rw [winding, dite_eq_left h]
  exact h.choose_spec.unique hk

theorem hasWinding_winding (hz : Continuous z) (hp : Periodic z 1) (hne : ∀ t, z t ≠ 0) :
    HasWinding z (winding z) := by
  obtain ⟨k, hk⟩ := exists_winding hz hp hne
  rwa [hk.winding_eq]

theorem winding_homotopy {Z : unitInterval → ℝ → ℂ} (hZ : Continuous (uncurry Z))
    (hP : ∀ u, Periodic (Z u) 1) (hne : ∀ u t, Z u t ≠ 0) :
    ∃ k : ℤ, ∀ u, HasWinding (Z u) k := by
  let _ : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨p, hp, he⟩ := log_lift hZ (fun x => hne x.1 x.2)
  obtain ⟨k, hk⟩ := log_difference (p := fun x : unitInterval × ℝ => p (x.1, x.2 + 1))
    (hp.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) hp (by
      intro x
      rw [he, he]
      exact hP x.1 x.2)
  exact ⟨k, fun u => ⟨fun t => p (u, t), hp.comp (continuous_const.prodMk continuous_id),
    fun t => he (u, t), fun t => hk (u, t)⟩⟩

def turns (k : ℤ) (t : ℝ) : ℂ := Complex.exp (t * logTurn k)

theorem hasWinding_turns (k : ℤ) : HasWinding (turns k) k := by
  refine ⟨fun t => t * logTurn k, by fun_prop, fun _ => rfl, fun t => ?_⟩
  simp only [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]

@[simp] theorem winding_turns (k : ℤ) : winding (turns k) = k :=
  (hasWinding_turns k).winding_eq

theorem turns_eq (k : ℤ) (t : ℝ) :
    turns k t = Complex.exp (↑(t * k * (2 * Real.pi)) * Complex.I) := by
  unfold turns logTurn
  push_cast
  simp only [mul_assoc]

theorem HasWinding.homotopy_to {w : ℝ → ℂ} (hk : HasWinding z k) (hj : HasWinding w k) :
    ∃ Z : unitInterval → ℝ → ℂ, Continuous (uncurry Z) ∧
      (∀ u, Periodic (Z u) 1) ∧ (∀ u t, Z u t ≠ 0) ∧ Z 0 = z ∧ Z 1 = w := by
  obtain ⟨p, hp, he, hpk⟩ := hk
  obtain ⟨q, hq, hf, hqk⟩ := hj
  let Z (u : unitInterval) (t : ℝ) :=
    Complex.exp ((1 - (u.val : ℂ)) * p t + u.val * q t)
  refine ⟨Z, ?_, ?_, fun u t => Complex.exp_ne_zero _, ?_, ?_⟩
  · unfold uncurry Z
    fun_prop
  · intro u t
    unfold Z
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨k, ?_⟩
    rw [hpk, hqk]
    unfold logTurn
    ring
  · funext t
    simp [Z, he]
  · funext t
    simp [Z, hf]

theorem HasWinding.homotopy (hk : HasWinding z k) :
    ∃ Z : unitInterval → ℝ → ℂ, Continuous (uncurry Z) ∧
      (∀ u, Periodic (Z u) 1) ∧ (∀ u t, Z u t ≠ 0) ∧ Z 0 = z ∧ Z 1 = turns k :=
  hk.homotopy_to (hasWinding_turns k)

end LeanK6.Divisibility.Framing
