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

public import LeanK6.LinkInvariants.FramingMotion.Segments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

local notation "J" => unitInterval

def balance (D W : J → ℝ → E3) (p q : ℝ → ℂ) (t : ℝ) : ℂ :=
  drift D W p q (side (D 0 t 1)) (fun _ => t)

variable {n : ℕ} [NeZero n]

def poleChange (V : J → Fin n → E3) (k : Fin n) : ℤ :=
  if extremum (V 0) k then
    sign (velocity (V 0) k 1) * poleIndex (fun u => horizontalAt (V u) k)
  else 0

variable {a b : J → E3} {D W : J → ℝ → E3} {p q : ℝ → ℂ} {T : ℝ → ℝ}
  {V U : J → Fin n → E3}

theorem LoggedMotion.balance_affine (h : LoggedMotion D W p q)
    (ht : Continuous T) (hd : ∀ u t, t ∈ Icc (0 : ℝ) 1 → D u (T t) = blend (a u) (b u) t)
    (ha : Continuous a) (hb : Continuous b) (hn : ∀ u, a u 1 ≠ 0) (hm : ∀ u, b u 1 ≠ 0) :
    balance D W p q (T 1) - balance D W p q (T 0) = logTurn (segmentIndex a b) := by
  rw [balance,balance,hd _ _ (by simp),hd _ _ (by simp),blend_zero,blend_one]
  exact h.drift_affine ht hd ha hb hn hm

theorem LoggedMotion.balance_period (h : LoggedMotion D W p q)
    {i j : ℤ} (hi : ∀ t, p (t+1) = p t + logTurn i) (hj : ∀ t, q (t+1) = q t + logTurn j) :
    balance D W p q 1 - balance D W p q 0 = logTurn (j-i) := by
  have hd : D 0 1 = D 0 0 := by simpa using h.periodic 0 0
  rw [balance,balance,hd]
  exact h.drift_period hi hj _

theorem LoggedMotion.balance_cell (h : LoggedMotion (fun u => roundedDirection (V u)) W p q)
    (hv : Continuous V) (hf : ∀ u, NoFlat (V u)) (k : Fin n) :
    balance (fun u => roundedDirection (V u)) W p q ((k.val + 1 : ℝ) / n) -
    balance (fun u => roundedDirection (V u)) W p q (k.val / (n : ℝ)) = logTurn (poleChange V k) := by
  have h₁ := h.balance_affine (T := fun t => (k.val + t / 2) / n) (by fun_prop)
    (fun u _ ht => (rounded_corner (V u) (V u) k ht).1)
    (continuous_velocity hv (k-1)) (continuous_velocity hv k)
    (fun u => (hf u).ne _) (fun u => (hf u).ne _)
  have h₂ := h.balance_affine (T := fun t => (k.val + (1+t) / 2) / n) (by fun_prop)
    (fun u _ ht => by rw [blend_self]; exact (rounded_edge (V u) (V u) k ht).1)
    (continuous_velocity hv k) (continuous_velocity hv k)
    (fun u => (hf u).ne _) (fun u => (hf u).ne _)
  have hz : segmentIndex (fun u => velocity (V u) k) (fun u => velocity (V u) k) = 0 :=
    ite_eq_right (not_lt.mpr (mul_self_nonneg _))
  rw [hz,show logTurn 0 = 0 by simp [logTurn],sub_eq_zero] at h₂
  norm_num at h₁ h₂
  rw [h₂]
  exact h₁

theorem Motion.change_general (h : Motion (fun u => roundedDirection (V u)) W)
    (hv : Continuous V) (hf : ∀ u, NoFlat (V u))
    (hr₀ : ProjectedRegular (V 0)) (hr₁ : ProjectedRegular (V 1)) :
    correction (roundedDirection (V 1)) (W 1) - correction (roundedDirection (V 0)) (W 0) =
      ∑ k, poleChange V k := by
  obtain ⟨p,hp,he,hi⟩ := hr₀.direction.hasWinding (h.at_time 0)
  obtain ⟨q,hq,hj,hl⟩ := hr₁.direction.hasWinding (h.at_time 1)
  have hm : LoggedMotion (fun u => roundedDirection (V u)) W p q :=
    ⟨h,hr₀.direction,hr₁.direction,hp,hq,he,hj⟩
  let f (m : ℕ) := balance (fun u => roundedDirection (V u)) W p q (m / (n : ℝ))
  have hstep (k : Fin n) : f (k.val+1) - f k.val = logTurn (poleChange V k) := by
    simp only [f,Nat.cast_add,Nat.cast_one]
    exact hm.balance_cell hv hf k
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply logTurn_injective
  symm
  calc
    _ = ∑ k, logTurn (poleChange V k) := by simp [logTurn, Finset.sum_mul]
    _ = ∑ k : Fin n, (f (k.val+1) - f k.val) :=
      Finset.sum_congr rfl (fun k _ => (hstep k).symm)
    _ = f n - f 0 := (Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i) n).trans
      (Finset.sum_range_sub f n)
    _ = _ := by
      simp only [f, div_self hn, Nat.cast_zero,zero_div]
      exact hm.balance_period hi hl

theorem change_rounded_general (hv : Continuous V) (hw : Continuous U)
    (ht : ∀ u t, LinearIndependent ℝ ![roundedDirection (V u) t, roundedField (U u) t])
    (hf : ∀ u, NoFlat (V u)) (hr₀ : ProjectedRegular (V 0)) (hr₁ : ProjectedRegular (V 1)) :
    correction (roundedDirection (V 1)) (roundedField (U 1)) -
    correction (roundedDirection (V 0)) (roundedField (U 0)) = ∑ k, poleChange V k :=
  (rounded_motion hv hw ht).change_general hv hf hr₀ hr₁

end LeanK6.Divisibility.FramingMotion
