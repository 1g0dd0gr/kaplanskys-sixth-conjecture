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

public import LeanK6.ColoredSpheres.Cabling.Band

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §4.5. Forgetting one strand of an ordered motion. The outer mark of a
sphere is kept outside the disk. A chord which ends at this mark becomes
trivial, and the chords between the other marks are unchanged. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Equiv

variable (m : ℕ)

/-- The crossing of the strands `i` and `i+1` after removing the strand
which starts at position `j` on the left. -/
def rest (i j : ℕ) : Disk m :=
  if m < j then 1 else if j < i then gen m (i-1) else if j ≤ i+1 then 1 else gen m i

def restLetter (i : ℕ) : Wreath (Disk m) :=
  if i < m then ⟨rest m i,swap i (i+1)⟩ else 1

variable {m}

theorem rest_out {i x : ℕ} (h : m < x) : rest m i x = 1 := ite_eq_left h

theorem rest_low {i x : ℕ} (hx : x ≤ m) (h : x < i) : rest m i x = gen m (i-1) := by
  rw [rest,ite_eq_right (by omega),ite_eq_left h]

theorem rest_mid {i x : ℕ} (hx : x ≤ m) (h₁ : i ≤ x) (h₂ : x ≤ i+1) : rest m i x = 1 := by
  rw [rest,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left h₂]

theorem rest_high {i x : ℕ} (hx : x ≤ m) (h : i+1 < x) : rest m i x = gen m i := by
  rw [rest,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem rest_far {i j : ℕ} (h : i+1 < j) (hj : j < m) (x : ℕ) :
    rest m i x * rest m j (swap i (i+1) x) = rest m j x * rest m i (swap j (j+1) x) := by
  have f := (relations m).far
  by_cases hm : m < x
  · rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ j by omega) (show x ≠ j+1 by omega),
      rest_out hm,rest_out hm]
  have hx : x ≤ m := by omega
  rcases lt_trichotomy x i with h₁|rfl|h₁
  · rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ j by omega) (show x ≠ j+1 by omega),
      rest_low hx h₁,rest_low hx (show x < j by omega)]
    exact f _ _ (by omega)
  · rw [swap_apply_left,swap_apply_of_ne_of_ne (show x ≠ j by omega) (show x ≠ j+1 by omega),
      rest_mid hx le_rfl (by omega),rest_low (by omega) (show x+1 < j by omega),
      rest_low hx (show x < j by omega),one_mul,mul_one]
  by_cases h₂ : x = i+1
  · subst x
    rw [swap_apply_right,swap_apply_of_ne_of_ne (show i+1 ≠ j by omega) (show i+1 ≠ j+1 by omega),
      rest_mid hx (by omega) le_rfl,rest_low (by omega) (show i < j by omega),
      rest_low hx (show i+1 < j by omega),one_mul,mul_one]
  rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) h₂]
  rcases lt_trichotomy x j with h₃|rfl|h₃
  · rw [swap_apply_of_ne_of_ne (show x ≠ j by omega) (show x ≠ j+1 by omega),
      rest_high hx (show i+1 < x by omega),rest_low hx h₃]
    exact f _ _ (by omega)
  · rw [swap_apply_left,rest_high hx (show i+1 < x by omega),rest_mid hx le_rfl (by omega),
      rest_high (by omega) (show i+1 < x+1 by omega),mul_one,one_mul]
  by_cases h₄ : x = j+1
  · subst x
    rw [swap_apply_right,rest_high hx (show i+1 < j+1 by omega),rest_mid hx (by omega) le_rfl,
      rest_high (by omega) (show i+1 < j by omega),mul_one,one_mul]
  rw [swap_apply_of_ne_of_ne (show x ≠ j by omega) h₄,rest_high hx (show i+1 < x by omega),
    rest_high hx (show j+1 < x by omega)]
  exact f _ _ h

theorem rest_three {i : ℕ} (h : i+1 < m) (x : ℕ) :
    rest m i x * rest m (i+1) (swap i (i+1) x) *
        rest m i (swap (i+1) (i+1+1) (swap i (i+1) x)) =
      rest m (i+1) x * rest m i (swap (i+1) (i+1+1) x) *
        rest m (i+1) (swap i (i+1) (swap (i+1) (i+1+1) x)) := by
  have t := (relations m).three
  by_cases hm : m < x
  · rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ i+1 by omega) (show x ≠ i+1+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega),
      rest_out hm,rest_out hm]
  have hx : x ≤ m := by omega
  rcases lt_trichotomy x i with h₁|rfl|h₁
  · rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ i+1 by omega) (show x ≠ i+1+1 by omega),
      swap_apply_of_ne_of_ne (show x ≠ i by omega) (show x ≠ i+1 by omega),
      rest_low hx h₁,rest_low hx (show x < i+1 by omega),Nat.add_sub_cancel]
    have := t (i-1) (by omega)
    rwa [show i-1+1 = i by omega] at this
  · rw [swap_apply_left,swap_apply_left,
      swap_apply_of_ne_of_ne (show x ≠ x+1 by omega) (show x ≠ x+1+1 by omega),swap_apply_left,
      rest_mid hx le_rfl (by omega),
      rest_mid (i := x+1) (x := x+1) (by omega) le_rfl (by omega),
      rest_high (i := x) (x := x+1+1) (by omega) (by omega),
      rest_low hx (show x < x+1 by omega),Nat.add_sub_cancel]
    simp only [one_mul,mul_one]
  by_cases h₂ : x = i+1
  · subst x
    rw [swap_apply_right,swap_apply_left,
      swap_apply_of_ne_of_ne (show i ≠ i+1 by omega) (show i ≠ i+1+1 by omega),
      swap_apply_of_ne_of_ne (show i+1+1 ≠ i by omega) (show i+1+1 ≠ i+1 by omega),
      rest_mid (i := i) (x := i+1) (by omega) (by omega) le_rfl,
      rest_low (i := i+1) (x := i) (by omega) (by omega),Nat.add_sub_cancel,
      rest_mid (i := i) (x := i) (by omega) le_rfl (by omega),
      rest_mid (i := i+1) (x := i+1) (by omega) le_rfl (by omega),
      rest_high (i := i) (x := i+1+1) (by omega) (by omega),
      rest_mid (i := i+1) (x := i+1+1) (by omega) (by omega) le_rfl]
  by_cases h₃ : x = i+1+1
  · subst x
    rw [swap_apply_of_ne_of_ne (show i+1+1 ≠ i by omega) (show i+1+1 ≠ i+1 by omega),
      swap_apply_right,swap_apply_right,
      rest_high (i := i) (x := i+1+1) (by omega) (by omega),
      rest_mid (i := i+1) (x := i+1+1) (by omega) (by omega) le_rfl,
      rest_mid (i := i) (x := i+1) (by omega) (by omega) le_rfl,
      rest_low (i := i+1) (x := i) (by omega) (by omega),Nat.add_sub_cancel]
    simp only [one_mul,mul_one]
  rw [swap_apply_of_ne_of_ne (show x ≠ i by omega) h₂,swap_apply_of_ne_of_ne h₂ h₃,
    swap_apply_of_ne_of_ne (show x ≠ i by omega) h₂,
    rest_high hx (show i+1 < x by omega),rest_high hx (show i+1+1 < x by omega)]
  exact t i (by omega)

variable (m) in
theorem restLetters : Relations (m+1) (restLetter m) where
  small i h := ite_eq_right (by omega)
  far i j h := by
    unfold restLetter
    split_ifs
    · apply SemidirectProduct.ext
      · funext x
        change rest m i x * rest m j ((swap i (i+1))⁻¹ x) =
          rest m j x * rest m i ((swap j (j+1))⁻¹ x)
        rw [swap_inv,swap_inv]
        exact rest_far h (by omega) x
      · change swap i (i+1) * swap j (j+1) = swap j (j+1) * swap i (i+1)
        exact (Perm.Disjoint.commute fun x => by
          by_cases e : x = i ∨ x = i+1
          · exact Or.inr (swap_apply_of_ne_of_ne (by omega) (by omega))
          · exact Or.inl (swap_apply_of_ne_of_ne (by omega) (by omega))).eq
    all_goals simp
  three i h := by
    unfold restLetter
    rw [ite_eq_left (show i < m by omega),ite_eq_left (show i+1 < m by omega)]
    apply SemidirectProduct.ext
    · funext x
      change rest m i x * rest m (i+1) ((swap i (i+1))⁻¹ x) *
          rest m i ((swap i (i+1) * swap (i+1) (i+1+1))⁻¹ x) =
        rest m (i+1) x * rest m i ((swap (i+1) (i+1+1))⁻¹ x) *
          rest m (i+1) ((swap (i+1) (i+1+1) * swap i (i+1))⁻¹ x)
      rw [mul_inv_rev,mul_inv_rev,swap_inv,swap_inv]
      exact rest_three (by omega) x
    · change swap i (i+1) * swap (i+1) (i+1+1) * swap i (i+1) =
        swap (i+1) (i+1+1) * swap i (i+1) * swap (i+1) (i+1+1)
      rw [swap_mul_swap_mul_swap (by omega) (by omega),swap_comm (i+1) (i+1+1),
        swap_comm i (i+1),swap_mul_swap_mul_swap (by omega) (by omega),swap_comm]

variable (m) in
def remove : Disk (m+1) →* Wreath (Disk m) := (restLetters m).lift

theorem remove_gen {i : ℕ} (h : i < m) : remove m (gen (m+1) i) = ⟨rest m i,swap i (i+1)⟩ := by
  rw [remove,Relations.lift_gen,restLetter,ite_eq_left h]

theorem remove_place (b : Disk (m+1)) : (remove m b).right = place (m+1) b := by
  induction b using disk_induction with
  | one => rw [map_one,map_one]; rfl
  | atom i =>
    by_cases h : i < m
    · rw [remove_gen h,place_gen (by omega)]
    · rw [(relations (m+1)).small i (by omega),map_one,map_one]; rfl
  | mul a b ha hb => rw [map_mul,map_mul,← ha,← hb]; rfl
  | inv a ha => rw [map_inv,map_inv,← ha]; rfl

/-- Remove the strand which starts at position `j`. -/
def without (j : ℕ) (b : Disk (m+1)) : Disk m := (remove m b).left j

theorem without_gen {i : ℕ} (h : i < m) (j : ℕ) : without j (gen (m+1) i) = rest m i j := by
  rw [without,remove_gen h]

theorem without_mul (j : ℕ) (a b : Disk (m+1)) :
    without j (a*b) = without j a * without ((place (m+1) a)⁻¹ j) b := by
  rw [without,map_mul,← remove_place]
  rfl

theorem without_one (j : ℕ) : without j (1 : Disk (m+1)) = 1 := by
  rw [without,map_one]; rfl

theorem without_inv (j : ℕ) (a : Disk (m+1)) :
    without j a⁻¹ = (without (place (m+1) a j) a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := without_mul j a⁻¹ a
  rw [inv_mul_cancel,without_one,map_inv,inv_inv] at h
  exact h.symm

theorem without_conj (j : ℕ) (g : Disk (m+1)) {x : Disk (m+1)} (h : place (m+1) x = 1) :
    without j (g*x*g⁻¹) =
      without j g * without ((place (m+1) g)⁻¹ j) x * (without j g)⁻¹ := by
  rw [without_mul,without_mul,map_mul,h,mul_one,without_inv]
  rw [show (place (m+1) g) ((place (m+1) g)⁻¹ j) = j from (place (m+1) g).apply_symm_apply j]

theorem without_square (j i : ℕ) : without j (gen (m+1) i ^ 2) ∈ ordered m := by
  by_cases h : i < m
  · rw [pow_two,without_mul,place_gen (by omega),swap_inv,without_gen h,without_gen h]
    by_cases hm : m < j
    · rw [rest_out hm,one_mul,swap_apply_of_ne_of_ne (by omega) (by omega),rest_out hm]
      exact (ordered m).one_mem
    have hj : j ≤ m := by omega
    by_cases h₁ : j < i
    · rw [swap_apply_of_ne_of_ne (by omega) (by omega),rest_low hj h₁,← pow_two]
      exact gen_sq _
    by_cases h₂ : i+1 < j
    · rw [swap_apply_of_ne_of_ne (by omega) (by omega),rest_high hj h₂,← pow_two]
      exact gen_sq _
    · rw [rest_mid hj (by omega) (by omega),one_mul]
      by_cases h₃ : j = i
      · subst j
        rw [swap_apply_left,rest_mid (by omega) (by omega) le_rfl]
        exact (ordered m).one_mem
      · obtain rfl : j = i+1 := by omega
        rw [swap_apply_right,rest_mid (by omega) le_rfl (by omega)]
        exact (ordered m).one_mem
  · rw [(relations (m+1)).small i (by omega),one_pow,without_one]
    exact (ordered m).one_mem

theorem without_pure (j : ℕ) {b : Disk (m+1)} (h : b ∈ ordered (m+1)) :
    without j b ∈ ordered m := by
  change b ∈ Subgroup.closure (Group.conjugatesOfSet (squares (m+1))) at h
  induction h using Subgroup.closure_induction generalizing j with
  | mem x hx =>
    obtain ⟨_,⟨i,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    rw [without_conj j g (place_pure (gen_sq i))]
    exact (orderedNormal (m := m)).conj_mem _ (without_square _ i) _
  | one => rw [without_one]; exact (ordered m).one_mem
  | mul x y _ _ hx hy =>
    rw [without_mul]
    exact (ordered m).mul_mem (hx _) (hy _)
  | inv x _ hx =>
    rw [without_inv]
    exact (ordered m).inv_mem (hx _)

variable (m) in
/-- Forget the first strand of an ordered motion. -/
def forgetFirst : ordered (m+1) →* ordered m where
  toFun b := ⟨without 0 b.val,without_pure _ b.property⟩
  map_one' := Subtype.ext (without_one _)
  map_mul' a b := Subtype.ext (by
    change without 0 (a.val*b.val) = without 0 a.val * without 0 b.val
    rw [without_mul,place_pure a.property]
    rfl)

theorem without_up (b : Disk m) : without 0 (DiskBraids.up m b) = b ∧
    place (m+1) (DiskBraids.up m b) 0 = 0 := by
  induction b using disk_induction with
  | one => rw [map_one,without_one,map_one]; exact ⟨rfl,rfl⟩
  | atom i =>
    rw [up_gen]
    by_cases h : i+1 < m
    · refine ⟨?_,by rw [place_gen (by omega)]; exact swap_apply_of_ne_of_ne (by omega) (by omega)⟩
      rw [without_gen h,rest_low (Nat.zero_le _) (Nat.succ_pos _)]
      rfl
    · rw [(relations (m+1)).small (i+1) (by omega),(relations m).small i (by omega),without_one,
        map_one]
      exact ⟨rfl,rfl⟩
  | mul a b ha hb =>
    rw [map_mul,without_mul,map_mul]
    have e : (place (m+1) (DiskBraids.up m a))⁻¹ 0 = 0 := Perm.inv_eq_iff_eq.mpr ha.2.symm
    refine ⟨by rw [e,ha.1,hb.1],?_⟩
    rw [Perm.mul_apply,hb.2,ha.2]
  | inv a ha =>
    rw [map_inv,without_inv,map_inv,ha.2,ha.1]
    exact ⟨rfl,Perm.inv_eq_iff_eq.mpr ha.2.symm⟩

theorem forget_up (b : ordered m) : forgetFirst m (upPure m b) = b :=
  Subtype.ext (without_up b.val).1

/-- A chord from the forgotten mark becomes trivial. -/
theorem forget_chord_zero (t : ℕ) (h : t+1 ≤ m) : without 0 (Chords.chord (m+1) 0 t) = 1 := by
  induction t with
  | zero =>
    change without 0 (gen (m+1) 0 ^ 2) = 1
    rw [pow_two,without_mul,place_gen (by omega),swap_inv,swap_apply_left,without_gen (by omega),
      without_gen (by omega),rest_mid (Nat.zero_le _) le_rfl (by omega),
      rest_mid (by omega) (by omega) le_rfl,one_mul]
  | succ t ih =>
    change without 0 (gen (m+1) (0+t+1) * Chords.chord (m+1) 0 t * (gen (m+1) (0+t+1))⁻¹) = 1
    rw [without_conj 0 _ (place_pure (Chords.chord_mem _ _ _)),place_gen (by omega),swap_inv,
      swap_apply_of_ne_of_ne (by omega) (by omega),ih (by omega),mul_one,mul_inv_cancel]

theorem up_chord (l t : ℕ) :
    DiskBraids.up m (Chords.chord m l t) = Chords.chord (m+1) (l+1) t := by
  induction t with
  | zero =>
    change DiskBraids.up m (gen m l ^ 2) = gen (m+1) (l+1) ^ 2
    rw [map_pow,up_gen]
  | succ t ih =>
    change DiskBraids.up m (gen m (l+t+1) * Chords.chord m l t * (gen m (l+t+1))⁻¹) =
      gen (m+1) (l+1+t+1) * Chords.chord (m+1) (l+1) t * (gen (m+1) (l+1+t+1))⁻¹
    rw [map_mul,map_mul,map_inv,up_gen,ih,show l+1+t+1 = l+t+1+1 by omega]

theorem forget_chord_succ (l t : ℕ) :
    without 0 (Chords.chord (m+1) (l+1) t) = Chords.chord m l t := by
  rw [← up_chord]
  exact (without_up _).1

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
