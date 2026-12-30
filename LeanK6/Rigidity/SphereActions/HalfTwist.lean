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

public import LeanK6.ColoredSpheres.Cabling.Twisted
public import LeanK6.Rigidity.Cohomology.Geometry.GeoIdentification

@[expose] public section

set_option autoImplicit false

/-! §4.1. The positive lift of the permutation which reverses t
consecutive strands squares to the full twist of these strands. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

/-- The permutation which reverses the positions l, ..., l+t-1. -/
def flip (l t : ℕ) (h : l+t ≤ m) : Perm m :=
  Function.Involutive.toPerm
    (fun i => ⟨if l ≤ i.val ∧ i.val < l+t then l+(l+t-1-i.val) else i.val,by
      have := i.isLt
      split_ifs <;> omega⟩)
    (fun i => Fin.ext (by
      dsimp only
      split_ifs <;> omega))

theorem flip_val (l t : ℕ) (h : l+t ≤ m) (i : Fin m) :
    (flip l t h i).val = if l ≤ i.val ∧ i.val < l+t then l+(l+t-1-i.val) else i.val := rfl

theorem flip_symm (l t : ℕ) (h : l+t ≤ m) : (flip l t h).symm = flip l t h := rfl

theorem flip_inv (l t : ℕ) (h : l+t ≤ m) : (flip l t h)⁻¹ = flip l t h := rfl

/-- The cycle which moves the position l+t to the position l. -/
def cyc (l t : ℕ) (h : l+t < m) : Perm m where
  toFun i := ⟨if i.val = l+t then l else if l ≤ i.val ∧ i.val < l+t then i.val+1 else i.val,by
    have := i.isLt
    split_ifs <;> omega⟩
  invFun i := ⟨if i.val = l then l+t else if l < i.val ∧ i.val ≤ l+t then i.val-1 else i.val,by
    have := i.isLt
    split_ifs <;> omega⟩
  left_inv i := Fin.ext (by
    dsimp only
    split_ifs <;> omega)
  right_inv i := Fin.ext (by
    dsimp only
    split_ifs <;> omega)

theorem cyc_val (l t : ℕ) (h : l+t < m) (i : Fin m) : (cyc l t h i).val =
    if i.val = l+t then l else if l ≤ i.val ∧ i.val < l+t then i.val+1 else i.val := rfl

theorem cyc_inv_val (l t : ℕ) (h : l+t < m) (i : Fin m) : ((cyc l t h)⁻¹ i).val =
    if i.val = l then l+t else if l < i.val ∧ i.val ≤ l+t then i.val-1 else i.val := rfl

theorem edge_val (a : Edge m) (i : Fin m) :
    (a.s i).val = if i.val = a.i then a.i+1 else if i.val = a.i+1 then a.i else i.val := by
  by_cases h₁ : i = a.l
  · subst h₁
    rw [a.s_l,ite_eq_left (show a.l.val = a.i from rfl)]
    rfl
  by_cases h₂ : i = a.r
  · subst h₂
    rw [a.s_r,ite_eq_right (show ¬ a.r.val = a.i by change ¬ a.i+1 = a.i; omega),
      ite_eq_left (show a.r.val = a.i+1 from rfl)]
    rfl
  · have n₁ : ¬ i.val = a.i := fun e => h₁ (Fin.ext e)
    have n₂ : ¬ i.val = a.i+1 := fun e => h₂ (Fin.ext e)
    rw [a.fixed h₁ h₂,ite_eq_right n₁,ite_eq_right n₂]

theorem cyc_zero (l : ℕ) (h : l+0 < m) : cyc l 0 h = 1 := by
  ext i
  rw [cyc_val,Equiv.Perm.one_apply]
  split_ifs <;> omega

theorem positive_cyc (l t : ℕ) (h : l+t < m) : positive (cyc l t h) = under m l t := by
  induction t with
  | zero => rw [cyc_zero,positive.one]; rfl
  | succ t ih =>
    let a : Edge m := ⟨l+t,by omega⟩
    have ha : a.i = l+t := rfl
    have hl : a.l.val = l+t := rfl
    have hr : a.r.val = l+t+1 := rfl
    have e : cyc l (t+1) h = cyc l t (by omega) * a.s := by
      ext i
      rw [Equiv.Perm.mul_apply,cyc_val,cyc_val,edge_val,ha]
      split_ifs <;> omega
    have hs : cyc l t (by omega) a.l < cyc l t (by omega) a.r := by
      rw [Fin.lt_def,cyc_val,cyc_val,hl,hr]
      split_ifs <;> omega
    rw [e,positive.ascend hs,ih (by omega),Cable.under_last]

theorem positive_cyc_inv (l t : ℕ) (h : l+t < m) : positive (cyc l t h)⁻¹ = over m l t := by
  induction t generalizing l with
  | zero => rw [cyc_zero,inv_one,positive.one]; rfl
  | succ t ih =>
    let a : Edge m := ⟨l,by omega⟩
    have ha : a.i = l := rfl
    have hl : a.l.val = l := rfl
    have hr : a.r.val = l+1 := rfl
    have e : (cyc l (t+1) h)⁻¹ = (cyc (l+1) t (by omega))⁻¹ * a.s := by
      ext i
      rw [Equiv.Perm.mul_apply,cyc_inv_val,cyc_inv_val,edge_val,ha]
      split_ifs <;> omega
    have hs : (cyc (l+1) t (by omega))⁻¹ a.l < (cyc (l+1) t (by omega))⁻¹ a.r := by
      rw [Fin.lt_def,cyc_inv_val,cyc_inv_val,hl,hr]
      split_ifs <;> omega
    rw [e,positive.ascend hs,ih (l+1) (by omega)]
    rfl

theorem flip_zero (l : ℕ) (h : l+0 ≤ m) : flip l 0 h = 1 := by
  ext i
  rw [flip_val,Equiv.Perm.one_apply]
  split_ifs <;> omega

theorem flip_inversions (l t : ℕ) (h : l+t ≤ m) {p : Fin m × Fin m} :
    p ∈ inversions (flip l t h) ↔ p.1 < p.2 ∧ l ≤ p.1.val ∧ p.2.val < l+t := by
  simp only [mem_invset,flip_symm,Fin.lt_def,flip_val]
  split_ifs <;> omega

theorem positive_flip_under (l t : ℕ) (h : l+t < m) :
    positive (flip l (t+1) (by omega)) = positive (flip (l+1) t (by omega)) * under m l t := by
  rw [← positive_cyc l t h,positive.extend (x := flip (l+1) t (by omega)) (y := flip l (t+1) (by omega))]
  · congr 2
    ext i
    rw [flip_inv,Equiv.Perm.mul_apply,flip_val,flip_val,cyc_val]
    split_ifs <;> omega
  · intro p hp
    rw [flip_inversions] at hp ⊢
    omega

theorem positive_flip_over (l t : ℕ) (h : l+t < m) :
    positive (flip l (t+1) (by omega)) = over m l t * positive (flip (l+1) t (by omega)) := by
  rw [← positive_cyc_inv l t h,positive.extend (x := (cyc l t h)⁻¹) (y := flip l (t+1) (by omega))]
  · congr 2
    ext i
    rw [inv_inv,Equiv.Perm.mul_apply,flip_val,cyc_val,flip_val]
    split_ifs <;> omega
  · intro p hp
    rw [mem_invset,Fin.lt_def,Fin.lt_def] at hp
    change _ ∧ (cyc l t h p.2).val < (cyc l t h p.1).val at hp
    rw [cyc_val,cyc_val] at hp
    rw [flip_inversions,Fin.lt_def]
    split_ifs at hp <;> omega

theorem flip_commute (l t : ℕ) (h : l+t < m) {g : Disk m}
    (hg : ∀ i, l < i → i < l+t → Commute g (gen m i)) :
    Commute g (positive (flip (l+1) t (by omega))) := by
  induction t generalizing l with
  | zero => rw [flip_zero,positive.one]; exact Commute.one_right _
  | succ t ih =>
    rw [positive_flip_over (l+1) t (by omega)]
    refine Commute.mul_right ?_ (ih (l+1) (by omega) fun i h₁ h₂ => hg i (by omega) (by omega))
    exact commute_over fun j h₁ h₂ => hg j (by omega) (by omega)

/-- The square of the half twist is the full twist. -/
theorem half_square (l t : ℕ) (h : l+t ≤ m) : positive (flip l t h) ^ 2 = twist m l t := by
  induction t generalizing l with
  | zero => rw [flip_zero,positive.one,one_pow]; rfl
  | succ t ih =>
    have c : Commute (under m l t * over m l t) (positive (flip (l+1) t (by omega))) :=
      flip_commute l t (by omega) fun i h₁ h₂ => commute_around_gen (by omega) h₁ h₂
    rw [twist,← ih (l+1) (by omega),pow_two,pow_two]
    nth_rw 1 [positive_flip_under l t (by omega)]
    rw [positive_flip_over l t (by omega)]
    calc _ = positive (flip (l+1) t (by omega)) * (under m l t * over m l t) *
          positive (flip (l+1) t (by omega)) := by simp only [mul_assoc]
      _ = _ := by rw [← c.eq]; simp only [mul_assoc]

end LeanK6.PeriodMaps.Spheres
end
