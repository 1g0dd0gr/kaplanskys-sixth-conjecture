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

public import LeanK6.ColoredSpheres.Cabling.Doubling

@[expose] public section

/-! §4.2. Doubling a strand on the full twists of consecutive strands.
The twist about a disk goes to the twist about the disk with one more
mark, up to the twist of the small disk itself. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Equiv

variable {m : ℕ}

theorem place_under_low {l t j : ℕ} (h : l+t < m) (hj : j < l) :
    (place m (under m l t))⁻¹ j = j := by
  induction t generalizing l with
  | zero => rw [under,map_one]; rfl
  | succ t ih =>
    rw [under,map_mul,mul_inv_rev,Perm.mul_apply,place_gen (by omega),swap_inv,
      swap_apply_of_ne_of_ne (by omega) (by omega),ih (by omega) (by omega)]

theorem place_under_first {l t : ℕ} (h : l+t < m) :
    (place m (under m l t))⁻¹ l = l+t := by
  induction t generalizing l with
  | zero => rw [under,map_one]; rfl
  | succ t ih =>
    rw [under,map_mul,mul_inv_rev,Perm.mul_apply,place_gen (by omega),swap_inv,
      swap_apply_left,ih (by omega)]
    omega

theorem place_under_mid {l t j : ℕ} (h : l+t < m) (hl : l < j) (hj : j ≤ l+t) :
    (place m (under m l t))⁻¹ j = j-1 := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    rw [under,map_mul,mul_inv_rev,Perm.mul_apply,place_gen (by omega),swap_inv]
    by_cases e : j = l+1
    · subst j
      rw [swap_apply_right,place_under_low (by omega) (by omega)]
      omega
    · rw [swap_apply_of_ne_of_ne (by omega) e,ih (by omega) (by omega) (by omega)]

theorem place_under_high {l t j : ℕ} (h : l+t < m) (hj : l+t < j) :
    (place m (under m l t))⁻¹ j = j := by
  induction t generalizing l with
  | zero => rw [under,map_one]; rfl
  | succ t ih =>
    rw [under,map_mul,mul_inv_rev,Perm.mul_apply,place_gen (by omega),swap_inv,
      swap_apply_of_ne_of_ne (by omega) (by omega),ih (by omega) (by omega)]

theorem cable_under_low {l t j : ℕ} (h : l+t < m) (hj : j < l) :
    cable j (under m l t) = under (m+1) (l+1) t := by
  induction t generalizing l with
  | zero => rw [under,under,cable_one]
  | succ t ih =>
    rw [under,under,cable_mul,cable_gen (by omega),place_gen (by omega),swap_inv,
      swap_apply_of_ne_of_ne (by omega) (by omega),ih (by omega) (by omega),cross,
      ite_eq_left hj]

theorem cable_under_first {l t : ℕ} (h : l+t < m) :
    cable l (under m l t) = under (m+1) (l+1) t * under (m+1) l t := by
  induction t generalizing l with
  | zero => simp only [under,cable_one,mul_one]
  | succ t ih =>
    have c : Commute (gen (m+1) l) (under (m+1) (l+1+1) t) :=
      commute_under fun j _ _ => (relations (m+1)).far l j (by omega)
    rw [under,cable_mul,cable_gen (by omega),place_gen (by omega),swap_inv,swap_apply_left,
      ih (by omega),cross,ite_eq_right (lt_irrefl _),ite_eq_left rfl,under,under,mul_assoc,
      ← mul_assoc (gen (m+1) l),c.eq]
    simp only [mul_assoc]

theorem cable_under_mid {l t j : ℕ} (h : l+t < m) (hl : l < j) (hj : j ≤ l+t) :
    cable j (under m l t) = under (m+1) l (t+1) := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    rw [under,cable_mul,cable_gen (by omega),place_gen (by omega),swap_inv]
    by_cases e : j = l+1
    · subst j
      rw [swap_apply_right,cable_under_low (by omega) (by omega),cross,
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,under,under,mul_assoc]
    · rw [swap_apply_of_ne_of_ne (by omega) e,ih (by omega) (by omega) (by omega),cross,
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right e]
      rw [show under (m+1) l (t+1+1) = gen (m+1) l * under (m+1) (l+1) (t+1) from rfl]

theorem cable_under_high {l t j : ℕ} (h : l+t < m) (hj : l+t < j) :
    cable j (under m l t) = under (m+1) l t := by
  induction t generalizing l with
  | zero => rw [under,under,cable_one]
  | succ t ih =>
    rw [under,under,cable_mul,cable_gen (by omega),place_gen (by omega),swap_inv,
      swap_apply_of_ne_of_ne (by omega) (by omega),ih (by omega) (by omega),cross,
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem cable_over_low {l t j : ℕ} (h : l+t < m) (hj : j < l) :
    cable j (over m l t) = over (m+1) (l+1) t := by
  induction t generalizing l with
  | zero => rw [over,over,cable_one]
  | succ t ih =>
    have e : (place m (over m (l+1) t))⁻¹ j = j := by
      clear ih
      induction t generalizing l with
      | zero => rw [over,map_one]; rfl
      | succ t ih =>
        rw [over,map_mul,mul_inv_rev,Perm.mul_apply,ih (by omega) (by omega),
          place_gen (by omega),swap_inv,swap_apply_of_ne_of_ne (by omega) (by omega)]
    rw [over,over,cable_mul,e,cable_gen (by omega),ih (by omega) (by omega),cross,
      ite_eq_left hj]

theorem place_over_last {l t : ℕ} (h : l+t < m) :
    (place m (over m l t))⁻¹ (l+t) = l := by
  induction t generalizing l with
  | zero => rw [over,map_one]; rfl
  | succ t ih =>
    rw [over,map_mul,mul_inv_rev,Perm.mul_apply,show l+(t+1) = l+1+t by omega,ih (by omega),
      place_gen (by omega),swap_inv,swap_apply_right]

theorem place_over_mid {l t j : ℕ} (h : l+t < m) (hl : l ≤ j) (hj : j < l+t) :
    (place m (over m l t))⁻¹ j = j+1 := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    rw [over,map_mul,mul_inv_rev,Perm.mul_apply,place_gen (by omega),swap_inv]
    by_cases e : j = l
    · subst j
      have low : (place m (over m (l+1) t))⁻¹ l = l := by
        have key : ∀ s i, i+s < m → l < i → (place m (over m i s))⁻¹ l = l := by
          intro s
          induction s with
          | zero => intro i _ _; rw [over,map_one]; rfl
          | succ s ih =>
            intro i hi li
            rw [over,map_mul,mul_inv_rev,Perm.mul_apply,ih (i+1) (by omega) (by omega),
              place_gen (by omega),swap_inv,swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact key t (l+1) (by omega) (by omega)
      rw [low,swap_apply_left]
    · rw [ih (by omega) (by omega) (by omega),
        swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem place_over_high {l t j : ℕ} (h : l+t < m) (hj : l+t < j) :
    (place m (over m l t))⁻¹ j = j := by
  induction t generalizing l with
  | zero => rw [over,map_one]; rfl
  | succ t ih =>
    rw [over,map_mul,mul_inv_rev,Perm.mul_apply,ih (by omega) (by omega),
      place_gen (by omega),swap_inv,swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem cable_over_last {l t : ℕ} (h : l+t < m) :
    cable (l+t) (over m l t) = over (m+1) l t * over (m+1) (l+1) t := by
  induction t generalizing l with
  | zero => simp only [over,cable_one,mul_one]
  | succ t ih =>
    have c : Commute (gen (m+1) l) (over (m+1) (l+1+1) t) :=
      commute_over fun j _ _ => (relations (m+1)).far l j (by omega)
    have e : (place m (over m (l+1) t))⁻¹ (l+(t+1)) = l+1 := by
      rw [show l+(t+1) = l+1+t by omega,place_over_last (by omega)]
    rw [over,cable_mul,e,cable_gen (by omega),show l+(t+1) = l+1+t by omega,
      ih (by omega),cross,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,
      over,over]
    simp only [mul_assoc]
    rw [← mul_assoc (over (m+1) (l+1+1) t),← c.eq]
    simp only [mul_assoc]

theorem cable_over_mid {l t j : ℕ} (h : l+t < m) (hl : l ≤ j) (hj : j < l+t) :
    cable j (over m l t) = over (m+1) l (t+1) := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    rw [over,cable_mul,cable_gen (by omega)]
    by_cases e : j = l
    · subst j
      have low : (place m (over m (l+1) t))⁻¹ l = l := by
        have key : ∀ s i, i+s < m → l < i → (place m (over m i s))⁻¹ l = l := by
          intro s
          induction s with
          | zero => intro i _ _; rw [over,map_one]; rfl
          | succ s ih =>
            intro i hi li
            rw [over,map_mul,mul_inv_rev,Perm.mul_apply,ih (i+1) (by omega) (by omega),
              place_gen (by omega),swap_inv,swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact key t (l+1) (by omega) (by omega)
      rw [low,cable_over_low (by omega) (by omega),cross,ite_eq_right (lt_irrefl _),
        ite_eq_left rfl,over,over,mul_assoc]
    · rw [place_over_mid (by omega) (by omega) (by omega),
        ih (by omega) (by omega) (by omega),cross,ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega)]
      rw [show over (m+1) l (t+1+1) = over (m+1) (l+1) (t+1) * gen (m+1) l from rfl]

theorem cable_over_high {l t j : ℕ} (h : l+t < m) (hj : l+t < j) :
    cable j (over m l t) = over (m+1) l t := by
  induction t generalizing l with
  | zero => rw [over,over,cable_one]
  | succ t ih =>
    rw [over,over,cable_mul,place_over_high (by omega) (by omega),cable_gen (by omega),
      ih (by omega) (by omega),cross,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- The transposition of the two extreme strands has the same lift from
the left and from the right. -/
theorem flip {l t : ℕ} (h : l+t+1 < m) :
    over m (l+1) t * gen m l * under m (l+1) t =
      under m l t * gen m (l+t) * over m l t := by
  induction t generalizing l with
  | zero => simp only [over,under,mul_one,one_mul,Nat.add_zero]
  | succ t ih =>
    have co : Commute (gen m l) (over m (l+1+1) t) :=
      commute_over fun j _ _ => (relations m).far l j (by omega)
    have cu : Commute (gen m l) (under m (l+1+1) t) :=
      commute_under fun j _ _ => (relations m).far l j (by omega)
    have b := (relations m).three l (by omega)
    have i := ih (l := l+1) (by omega)
    calc
      _ = over m (l+1+1) t * (gen m (l+1) * gen m l * gen m (l+1)) * under m (l+1+1) t := by
        rw [over,under]; simp only [mul_assoc]
      _ = (over m (l+1+1) t * gen m l) * gen m (l+1) * (gen m l * under m (l+1+1) t) := by
        rw [← b]; simp only [mul_assoc]
      _ = gen m l * (over m (l+1+1) t * gen m (l+1) * under m (l+1+1) t) * gen m l := by
        rw [← co.eq,cu.eq]; simp only [mul_assoc]
      _ = _ := by
        rw [i,show l+1+t = l+(t+1) by omega,under,over]
        simp only [mul_assoc]

theorem place_around {l t : ℕ} (h : l+t < m) (j : ℕ) :
    (place m (under m l t * over m l t))⁻¹ j = j := by
  rw [map_mul,mul_inv_rev,Perm.mul_apply]
  have low (i) (hi : i < l) : (place m (over m l t))⁻¹ i = i := by
    have key : ∀ s u, u+s < m → i < u → (place m (over m u s))⁻¹ i = i := by
      intro s
      induction s with
      | zero => intro u _ _; rw [over,map_one]; rfl
      | succ s ih =>
        intro u hu iu
        rw [over,map_mul,mul_inv_rev,Perm.mul_apply,ih (u+1) (by omega) (by omega),
          place_gen (by omega),swap_inv,swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact key t l h hi
  rcases lt_trichotomy j l with hj|rfl|hj
  · rw [place_under_low h hj,low j hj]
  · rw [place_under_first h,place_over_last h]
  · by_cases e : j ≤ l+t
    · rw [place_under_mid h hj e,place_over_mid h (by omega) (by omega)]
      omega
    · rw [place_under_high h (by omega),place_over_high h (by omega)]

theorem place_twist {l t : ℕ} (h : l+t ≤ m) (j : ℕ) :
    (place m (twist m l t))⁻¹ j = j := by
  induction t generalizing l with
  | zero => rw [twist,map_one]; rfl
  | succ t ih =>
    rw [twist,map_mul,mul_inv_rev,Perm.mul_apply,place_around (by omega),ih (by omega)]

theorem cable_twist_low {l t j : ℕ} (h : l+t ≤ m) (hj : j < l) :
    cable j (twist m l t) = twist (m+1) (l+1) t := by
  induction t generalizing l with
  | zero => rw [twist,twist,cable_one]
  | succ t ih =>
    rw [twist,twist,cable_mul,place_around (by omega),ih (by omega) (by omega),cable_mul,
      place_under_low (by omega) hj,cable_under_low (by omega) hj,cable_over_low (by omega) hj]

theorem cable_twist_high {l t j : ℕ} (h : l+t ≤ m) (hj : l+t ≤ j) :
    cable j (twist m l t) = twist (m+1) l t := by
  induction t generalizing l with
  | zero => rw [twist,twist,cable_one]
  | succ t ih =>
    rw [twist,twist,cable_mul,place_around (by omega),ih (by omega) (by omega),cable_mul,
      place_under_high (by omega) (by omega),cable_under_high (by omega) (by omega),
      cable_over_high (by omega) (by omega)]

/-- The block of two strands takes part in the full twist, apart from
its own full twist. -/
theorem cable_twist_mid {l t j : ℕ} (h : l+t ≤ m) (hl : l ≤ j) (hj : j < l+t) :
    cable j (twist m l t) * gen (m+1) j ^ 2 = twist (m+1) l (t+1) := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    rw [twist,cable_mul,place_around (by omega)]
    by_cases e : j = l
    · subst j
      have c : Commute (gen (m+1) l ^ 2) (twist (m+1) (l+1+1) t) :=
        (commute_twist fun j _ _ => (relations (m+1)).far l j (by omega)).pow_left 2
      have f := flip (m := m+1) (l := l) (t := t) (by omega)
      have inner : gen (m+1) (l+t) * (over (m+1) l t * over (m+1) (l+1) t) =
          over (m+1) l t * over (m+1) (l+1) t * gen (m+1) l := by
        have := cable_inner (over m l t) (l+t)
        rw [cable_over_last (by omega),place_over_last (by omega)] at this
        exact this.symm
      have inner' : gen (m+1) l * (under (m+1) (l+1) t * under (m+1) l t) =
          under (m+1) (l+1) t * under (m+1) l t * gen (m+1) (l+t) := by
        have := cable_inner (under m l t) l
        rw [cable_under_first (by omega),place_under_first (by omega)] at this
        exact this.symm
      rw [cable_twist_low (by omega) (by omega),mul_assoc,← c.eq,← mul_assoc,cable_mul,
        cable_under_first (by omega),place_under_first (by omega),cable_over_last (by omega)]
      rw [twist,twist,← mul_assoc (under (m+1) l (t+1) * over (m+1) l (t+1))]
      refine congrArg (· * twist (m+1) (l+1+1) t) ?_
      symm
      calc
        _ = gen (m+1) l * under (m+1) (l+1) t *
            (over (m+1) (l+1) t * gen (m+1) l * under (m+1) (l+1) t) *
            over (m+1) (l+1) t := by rw [under,over]; simp only [mul_assoc]
        _ = (gen (m+1) l * (under (m+1) (l+1) t * under (m+1) l t)) *
            (gen (m+1) (l+t) * (over (m+1) l t * over (m+1) (l+1) t)) := by
              rw [f]; simp only [mul_assoc]
        _ = under (m+1) (l+1) t * under (m+1) l t *
            (gen (m+1) (l+t) * (gen (m+1) (l+t) *
              (over (m+1) l t * over (m+1) (l+1) t))) := by
              rw [inner']; simp only [mul_assoc]
        _ = under (m+1) (l+1) t * under (m+1) l t *
            (over (m+1) l t * over (m+1) (l+1) t) * gen (m+1) l ^ 2 := by
              rw [inner,← mul_assoc (gen (m+1) (l+t)),inner,pow_two]
              simp only [mul_assoc]
    · have a : cable j (under m l t * over m l t) =
          under (m+1) l (t+1) * over (m+1) l (t+1) := by
        rw [cable_mul,cable_under_mid (by omega) (by omega) (by omega),
          place_under_mid (by omega) (by omega) (by omega),
          cable_over_mid (by omega) (by omega) (by omega)]
      rw [a,mul_assoc,ih (by omega) (by omega) (by omega)]
      rfl

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
