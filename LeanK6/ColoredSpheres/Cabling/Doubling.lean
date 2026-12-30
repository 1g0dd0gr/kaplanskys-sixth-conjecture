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

public import LeanK6.ColoredSpheres.RibbonOperators.Nested
public import LeanK6.ColoredSpheres.RibbonOperators.Pad
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.End

@[expose] public section

/-! §4.2. Replace one mark of a disk by a disk with two marks. The motion
of the mark carries this disk rigidly. On braids this is the substitution
which doubles one strand; it is compatible with products after following
the doubled strand. The strands are numbered from zero. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Equiv

/-- Follow the marked positions through a braid. -/
def follow (A : Type*) [Group A] : Perm ℕ →* MulAut (ℕ → A) where
  toFun π :=
    { toFun := fun F j => F (π⁻¹ j)
      invFun := fun F j => F (π j)
      left_inv := fun F => funext fun j => congrArg F (π.symm_apply_apply j)
      right_inv := fun F => funext fun j => congrArg F (π.apply_symm_apply j)
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' π τ := by
    apply MulEquiv.ext
    intro F
    funext j
    change F ((π*τ)⁻¹ j) = F (τ⁻¹ (π⁻¹ j))
    rw [mul_inv_rev]
    rfl

abbrev Wreath (A : Type*) [Group A] := (ℕ → A) ⋊[follow A] Perm ℕ

variable (m : ℕ)

/-- The crossing of the strands `i` and `i+1` after doubling the strand
which starts at position `j` on the left. -/
def cross (i j : ℕ) : Disk (m+1) :=
  if j < i then gen (m+1) (i+1)
  else if j = i then gen (m+1) (i+1) * gen (m+1) i
  else if j = i+1 then gen (m+1) i * gen (m+1) (i+1)
  else gen (m+1) i

def letter (i : ℕ) : Wreath (Disk (m+1)) :=
  if i+1 < m then ⟨cross m i, swap i (i+1)⟩ else 1

variable {m}

theorem cross_far {i j : ℕ} (h : i+1 < j) (x : ℕ) :
    cross m i x * cross m j (swap i (i+1) x) = cross m j x * cross m i (swap j (j+1) x) := by
  have f := (relations (m+1)).far
  have a := f i j h
  have b := f (i+1) (j+1) (by omega)
  have c := f i (j+1) (by omega)
  rcases lt_trichotomy x i with hx|rfl|hx
  · rw [swap_apply_of_ne_of_ne (by omega) (by omega),
      swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp only [cross,ite_eq_left hx,ite_eq_left (show x < j by omega)]
    exact b
  · rw [swap_apply_left,swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp only [cross,lt_irrefl,ite_false,ite_true,ite_eq_left (show x+1 < j by omega),
      ite_eq_left (show x < j by omega)]
    rw [mul_assoc,c,← mul_assoc,b,mul_assoc]
  · by_cases e : x = i+1
    · subst x
      rw [swap_apply_right,swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp only [cross,ite_eq_right (show ¬i+1 < i by omega),ite_eq_right (show i+1 ≠ i by omega),ite_true,
        ite_eq_left h,ite_eq_left (show i < j by omega)]
      rw [mul_assoc,b,← mul_assoc,c,mul_assoc]
    rw [swap_apply_of_ne_of_ne (by omega) e]
    have hi (y) (hy : i+1 < y) : cross m i y = gen (m+1) i := by
      simp only [cross,ite_eq_right (show ¬y < i by omega),ite_eq_right (show y ≠ i by omega),
        ite_eq_right (show y ≠ i+1 by omega)]
    rcases lt_trichotomy x j with hj|rfl|hj
    · rw [swap_apply_of_ne_of_ne (by omega) (by omega),hi x (by omega)]
      simp only [cross,ite_eq_left hj]
      exact c
    · rw [swap_apply_left,hi x h,hi (x+1) (by omega)]
      simp only [cross,lt_irrefl,ite_false,ite_true]
      rw [← mul_assoc,c,mul_assoc,a,mul_assoc]
    · by_cases e' : x = j+1
      · subst x
        rw [swap_apply_right,hi _ (by omega),hi j h]
        simp only [cross,ite_eq_right (show ¬j+1 < j by omega),ite_eq_right (show j+1 ≠ j by omega),ite_true]
        rw [← mul_assoc,a,mul_assoc,c,mul_assoc]
      rw [swap_apply_of_ne_of_ne (by omega) e',hi x (by omega)]
      simp only [cross,ite_eq_right (show ¬x < j by omega),ite_eq_right (show x ≠ j by omega),ite_eq_right e']
      exact a

theorem cross_three {i : ℕ} (h : i+2 < m) (x : ℕ) :
    cross m i x * cross m (i+1) (swap i (i+1) x) *
        cross m i (swap (i+1) (i+1+1) (swap i (i+1) x)) =
      cross m (i+1) x * cross m i (swap (i+1) (i+1+1) x) *
        cross m (i+1) (swap i (i+1) (swap (i+1) (i+1+1) x)) := by
  have a := (relations (m+1)).three i (by omega)
  have b := (relations (m+1)).three (i+1) (by omega)
  have c := (relations (m+1)).far i (i+1+1) (by omega)
  by_cases h₀ : x < i
  · rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ i+1 by omega) (show x ≠ i+1+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega)]
    simp only [cross,ite_eq_left h₀,ite_eq_left (show x < i+1 by omega)]
    exact b
  by_cases h₁ : x = i
  · subst x
    rw [swap_apply_left,swap_apply_left,
      swap_apply_of_ne_of_ne (show i ≠ i+1 by omega) (show i ≠ i+1+1 by omega),
      swap_apply_left]
    simp only [cross,lt_irrefl,ite_false,ite_true,ite_eq_left (show i < i+1 by omega),
      ite_eq_right (show ¬i+1+1 < i by omega),ite_eq_right (show i+1+1 ≠ i by omega),
      ite_eq_right (show i+1+1 ≠ i+1 by omega)]
    calc
      _ = gen (m+1) (i+1) * (gen (m+1) i * gen (m+1) (i+1+1)) *
          gen (m+1) (i+1) * gen (m+1) i := by simp only [mul_assoc]
      _ = gen (m+1) (i+1) * gen (m+1) (i+1+1) *
          (gen (m+1) i * gen (m+1) (i+1) * gen (m+1) i) := by rw [c]; simp only [mul_assoc]
      _ = gen (m+1) (i+1) * gen (m+1) (i+1+1) * gen (m+1) (i+1) *
          gen (m+1) i * gen (m+1) (i+1) := by rw [a]; simp only [mul_assoc]
      _ = gen (m+1) (i+1+1) * gen (m+1) (i+1) *
          (gen (m+1) (i+1+1) * gen (m+1) i) * gen (m+1) (i+1) := by
            rw [b]; simp only [mul_assoc]
      _ = _ := by rw [← c]; simp only [mul_assoc]
  by_cases h₂ : x = i+1
  · subst x
    rw [swap_apply_right,
      swap_apply_of_ne_of_ne (show i ≠ i+1 by omega) (show i ≠ i+1+1 by omega),
      swap_apply_left,
      swap_apply_of_ne_of_ne (show i+1+1 ≠ i by omega) (show i+1+1 ≠ i+1 by omega)]
    simp only [cross,lt_irrefl,ite_false,ite_true,ite_eq_left (show i < i+1 by omega),
      ite_eq_right (show ¬i+1 < i by omega),ite_eq_right (show i+1 ≠ i by omega),
      ite_eq_right (show ¬i+1+1 < i by omega),ite_eq_right (show i+1+1 ≠ i by omega),
      ite_eq_right (show i+1+1 ≠ i+1 by omega),ite_eq_right (show ¬i+1+1 < i+1 by omega)]
    calc
      _ = gen (m+1) i * (gen (m+1) (i+1) * gen (m+1) (i+1+1) * gen (m+1) (i+1)) *
          gen (m+1) i := by simp only [mul_assoc]
      _ = (gen (m+1) i * gen (m+1) (i+1+1)) * gen (m+1) (i+1) *
          (gen (m+1) (i+1+1) * gen (m+1) i) := by rw [b]; simp only [mul_assoc]
      _ = gen (m+1) (i+1+1) * (gen (m+1) i * gen (m+1) (i+1) * gen (m+1) i) *
          gen (m+1) (i+1+1) := by rw [c]; simp only [mul_assoc]; rw [c]
      _ = _ := by rw [a]; simp only [mul_assoc]
  by_cases h₃ : x = i+1+1
  · subst x
    rw [swap_apply_of_ne_of_ne (show i+1+1 ≠ i by omega) (show i+1+1 ≠ i+1 by omega),
      swap_apply_right,swap_apply_right]
    simp only [cross,lt_irrefl,ite_false,ite_true,ite_eq_left (show i < i+1 by omega),
      ite_eq_right (show ¬i+1 < i by omega),ite_eq_right (show i+1 ≠ i by omega),
      ite_eq_right (show ¬i+1+1 < i by omega),ite_eq_right (show i+1+1 ≠ i by omega),
      ite_eq_right (show i+1+1 ≠ i+1 by omega),ite_eq_right (show ¬i+1+1 < i+1 by omega)]
    calc
      _ = gen (m+1) i * gen (m+1) (i+1) * (gen (m+1) (i+1+1) * gen (m+1) i) *
          gen (m+1) (i+1) := by simp only [mul_assoc]
      _ = (gen (m+1) i * gen (m+1) (i+1) * gen (m+1) i) * gen (m+1) (i+1+1) *
          gen (m+1) (i+1) := by rw [← c]; simp only [mul_assoc]
      _ = gen (m+1) (i+1) * gen (m+1) i *
          (gen (m+1) (i+1) * gen (m+1) (i+1+1) * gen (m+1) (i+1)) := by
            rw [a]; simp only [mul_assoc]
      _ = gen (m+1) (i+1) * (gen (m+1) i * gen (m+1) (i+1+1)) *
          gen (m+1) (i+1) * gen (m+1) (i+1+1) := by rw [b]; simp only [mul_assoc]
      _ = _ := by rw [c]; simp only [mul_assoc]
  rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) h₂,
    swap_apply_of_ne_of_ne h₂ h₃,
    swap_apply_of_ne_of_ne (show x ≠ i by omega) h₂]
  simp only [cross,ite_eq_right (show ¬x < i by omega),ite_eq_right h₁,ite_eq_right h₂,
    ite_eq_right (show ¬x < i+1 by omega),ite_eq_right h₃]
  exact a

variable (m) in
theorem letters : Relations m (letter m) where
  small i h := ite_eq_right (by omega)
  far i j h := by
    unfold letter
    split_ifs
    · apply SemidirectProduct.ext
      · funext x
        change cross m i x * cross m j ((swap i (i+1))⁻¹ x) =
          cross m j x * cross m i ((swap j (j+1))⁻¹ x)
        rw [swap_inv,swap_inv]
        exact cross_far h x
      · change swap i (i+1) * swap j (j+1) = swap j (j+1) * swap i (i+1)
        exact (Perm.Disjoint.commute fun x => by
          by_cases e : x = i ∨ x = i+1
          · exact Or.inr (swap_apply_of_ne_of_ne (by omega) (by omega))
          · exact Or.inl (swap_apply_of_ne_of_ne (by omega) (by omega))).eq
    all_goals simp
  three i h := by
    unfold letter
    rw [ite_eq_left (show i+1 < m by omega),ite_eq_left (show i+1+1 < m by omega)]
    apply SemidirectProduct.ext
    · funext x
      change cross m i x * cross m (i+1) ((swap i (i+1))⁻¹ x) *
          cross m i ((swap i (i+1) * swap (i+1) (i+1+1))⁻¹ x) =
        cross m (i+1) x * cross m i ((swap (i+1) (i+1+1))⁻¹ x) *
          cross m (i+1) ((swap (i+1) (i+1+1) * swap i (i+1))⁻¹ x)
      rw [mul_inv_rev,mul_inv_rev,swap_inv,swap_inv]
      exact cross_three h x
    · change swap i (i+1) * swap (i+1) (i+1+1) * swap i (i+1) =
        swap (i+1) (i+1+1) * swap i (i+1) * swap (i+1) (i+1+1)
      rw [swap_mul_swap_mul_swap (by omega) (by omega),swap_comm (i+1) (i+1+1),
        swap_comm i (i+1),swap_mul_swap_mul_swap (by omega) (by omega),swap_comm]

variable (m) in
/-- All the strands are doubled one at a time. -/
def spread : Disk m →* Wreath (Disk (m+1)) := (letters m).lift

variable (m) in
/-- The strand at position `x` on the right starts at `place b x`. -/
def place : Disk m →* Perm ℕ := SemidirectProduct.rightHom.comp (spread m)

/-- Double the strand which starts at position `j`. -/
def cable (j : ℕ) (b : Disk m) : Disk (m+1) := (spread m b).left j

theorem place_gen {i : ℕ} (h : i+1 < m) : place m (gen m i) = swap i (i+1) := by
  change (spread m (gen m i)).right = _
  rw [spread,Relations.lift_gen,letter,ite_eq_left h]

theorem cable_gen {i : ℕ} (h : i+1 < m) (j : ℕ) : cable j (gen m i) = cross m i j := by
  rw [cable,spread,Relations.lift_gen,letter,ite_eq_left h]

theorem cable_mul (j : ℕ) (a b : Disk m) :
    cable j (a*b) = cable j a * cable ((place m a)⁻¹ j) b := by
  rw [cable,map_mul]
  rfl

theorem cable_one (j : ℕ) : cable j (1 : Disk m) = 1 := by
  rw [cable,map_one]
  rfl

theorem cable_inv (j : ℕ) (a : Disk m) : cable j a⁻¹ = (cable (place m a j) a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := cable_mul j a⁻¹ a
  rw [inv_mul_cancel,cable_one,map_inv,inv_inv] at h
  exact h.symm

/-- Braid the two parallel strands before or after the motion. -/
theorem cable_inner (b : Disk m) (j : ℕ) :
    cable j b * gen (m+1) ((place m b)⁻¹ j) = gen (m+1) j * cable j b := by
  induction b using disk_induction generalizing j with
  | one => rw [cable_one,map_one,one_mul,mul_one]; rfl
  | atom i =>
    by_cases h : i+1 < m
    · rw [cable_gen h,place_gen h,swap_inv]
      have f := (relations (m+1)).far
      have t := (relations (m+1)).three i (by omega)
      rcases lt_trichotomy j i with hj|rfl|hj
      · rw [swap_apply_of_ne_of_ne (by omega) (by omega),cross,ite_eq_left hj]
        exact (f j (i+1) (by omega)).symm
      · rw [swap_apply_left,cross,ite_eq_right (lt_irrefl _),ite_eq_left rfl,← mul_assoc]
        exact t.symm
      · by_cases e : j = i+1
        · subst j
          rw [swap_apply_right,cross,ite_eq_right (by omega),ite_eq_right (by omega),
            ite_eq_left rfl,← mul_assoc]
          exact t
        rw [swap_apply_of_ne_of_ne (by omega) e,cross,ite_eq_right (by omega),
          ite_eq_right (by omega),ite_eq_right e]
        exact f i j (by omega)
    · rw [(relations m).small i (by omega),cable_one,map_one,one_mul,mul_one]
      rfl
  | mul a b ha hb =>
    rw [cable_mul,map_mul,mul_inv_rev,mul_assoc]
    change _ * (cable _ b * gen (m+1) ((place m b)⁻¹ ((place m a)⁻¹ j))) = _
    rw [hb,← mul_assoc,ha,mul_assoc]
  | inv a ha =>
    have h := ha (place m a j)
    rw [show (place m a)⁻¹ (place m a j) = j from (place m a).symm_apply_apply j] at h
    rw [cable_inv,map_inv,inv_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,h,mul_inv_cancel_right]

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
