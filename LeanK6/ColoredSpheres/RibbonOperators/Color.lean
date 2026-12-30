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

public import LeanK6.ColoredSpheres.RibbonOperators.Finite

@[expose] public section

/-! # Colored stabilizers on words -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids

variable {G : Type*} [Group G] (m : ℕ)

variable {α : Type*}

theorem perm_apply_inverse (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x

def exchange : ℕ → List α → List α
  | 0, x::y::p => y::x::p
  | i+1, x::p => x::exchange i p
  | _, p => p

theorem exchange_pos (p : List α) (a b : α) (q : List α) :
    exchange p.length (p++a::b::q) = p++b::a::q := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (i :: ·) ih

theorem exchange_small (i : ℕ) (p : List α) (h : p.length ≤ i+1) :
    exchange i p = p := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] | [_] => rfl
    | _::_::_ => simp at h
  | succ i ih =>
    cases p with
    | nil => rfl
    | cons x p => exact congrArg (x :: ·) (ih p (by rw [List.length_cons] at h; omega))

theorem exchange_perm (i : ℕ) (p : List α) : (exchange i p).Perm p := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] | [_] => exact List.Perm.refl _
    | x::y::p => exact List.Perm.swap x y p
  | succ i ih =>
    cases p with
    | nil => exact .refl _
    | cons x p => exact .cons _ (ih p)

theorem exchange_twice (i : ℕ) (p : List α) : exchange i (exchange i p) = p := by
  induction i generalizing p with
  | zero => match p with | [] | [_] | _::_::_ => rfl
  | succ i ih =>
    cases p with
    | nil => rfl
    | cons x p => exact congrArg (x :: ·) (ih p)

theorem exchange_far (i j : ℕ) (h : i+1 < j) (p : List α) :
    exchange i (exchange j p) = exchange j (exchange i p) := by
  induction i generalizing j p with
  | zero =>
    obtain ⟨r,rfl⟩ : ∃ r, j = r+2 := ⟨j-2,by omega⟩
    match p with | [] | [_] | _::_::_ => rfl
  | succ i ih =>
    obtain ⟨j,rfl⟩ : ∃ t, j = t+1 := ⟨j-1,by omega⟩
    cases p with
    | nil => rfl
    | cons x p => exact congrArg (x :: ·) (ih j (by omega) p)

theorem exchange_three (i : ℕ) (p : List α) (h : i+2 < p.length) :
    exchange i (exchange (i+1) (exchange i p)) =
      exchange (i+1) (exchange i (exchange (i+1) p)) := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] | [_] | [_,_] => simp at h
    | _::_::_::_ => rfl
  | succ i ih =>
    cases p with
    | nil => rfl
    | cons x p => exact congrArg (x :: ·) (ih p (by rw [List.length_cons] at h; omega))

def switch (i : ℕ) (p : List α) : List α := if p.length = m then exchange i p else p

theorem switch_perm (i : ℕ) (p : List α) : (switch m i p).Perm p := by
  unfold switch
  split
  · exact exchange_perm i p
  · exact .refl _

theorem switch_twice (i : ℕ) (p : List α) : switch m i (switch m i p) = p := by
  by_cases h : p.length = m
  · rw [switch,ite_eq_left ((switch_perm m i p).length_eq.trans h),switch,ite_eq_left h,exchange_twice]
  · simp [switch,h]

def swapper (i : ℕ) : Equiv.Perm (List α) :=
  ⟨switch m i,switch m i,switch_twice m i,switch_twice m i⟩

theorem switch_apply (i : ℕ) (p : List α) :
    swapper m i p = if p.length = m then exchange i p else p := rfl

theorem switch_length (i : ℕ) (p : List α) : (swapper m i p).length = p.length :=
  (switch_perm m i p).length_eq

theorem switch_rel : Relations m (swapper m (α := α)) := by
  constructor
  · intro i hi
    apply Equiv.Perm.ext
    intro p
    rw [switch_apply,Equiv.Perm.one_apply]
    split
    · exact exchange_small _ _ (by omega)
    · rfl
  · intro i j he
    apply Equiv.Perm.ext
    intro p
    simp only [Equiv.Perm.mul_apply]
    by_cases h : p.length = m
    · rw [switch_apply,ite_eq_left ((switch_length m j p).trans h),switch_apply,ite_eq_left h,switch_apply,
        ite_eq_left ((switch_length m i p).trans h),switch_apply,ite_eq_left h,exchange_far i j he]
    · simp [switch_apply,h]
  · intro i he
    apply Equiv.Perm.ext
    intro p
    simp only [Equiv.Perm.mul_apply]
    by_cases h : p.length = m
    · have hs (i : ℕ) (p : List α) (h : p.length = m) : swapper m i p = exchange i p :=
        ite_eq_left h
      rw [hs i _ (by simp only [switch_length,h]),hs (i+1) _ (by simp only [switch_length,h]),
        hs _ _ h,hs (i+1) _ (by simp only [switch_length,h]),
        hs i _ (by simp only [switch_length,h]),hs _ _ h]
      exact exchange_three i p (by omega)
    · simp [switch_apply,h]

def shuffle : Disk m →* Equiv.Perm (List α) := (switch_rel m).lift

@[simp] theorem shuffle_gen (i : ℕ) : shuffle m (α := α) (gen m i) = swapper m i :=
  (switch_rel m).lift_gen _

theorem shuffle_perm {m : ℕ} (g : Disk m) (p : List α) : (shuffle m g p).Perm p := by
  induction g using disk_induction generalizing p with
  | one => rw [map_one]; exact .refl _
  | atom i => rw [shuffle_gen]; exact switch_perm m i p
  | inv g ih =>
    have he := ih (shuffle m g⁻¹ p)
    rw [map_inv,perm_apply_inverse] at he
    rw [map_inv]
    exact he.symm
  | mul g h ih ig =>
    rw [map_mul,Equiv.Perm.mul_apply]
    exact (ih _).trans (ig _)

theorem shuffle_length {m : ℕ} (g : Disk m) (p : List α) :
    (shuffle m g p).length = p.length := (shuffle_perm g p).length_eq

def colored (p : List α) : Subgroup (Disk p.length) where
  carrier := {g | shuffle p.length g p = p}
  one_mem' := by rw [Set.mem_ofPred_eq,map_one]; rfl
  mul_mem' := by
    intro a b ha hb
    change shuffle p.length a p = p at ha
    change shuffle p.length b p = p at hb
    rw [Set.mem_ofPred_eq,map_mul,Equiv.Perm.mul_apply,hb,ha]
  inv_mem' := by
    intro a ha
    change shuffle p.length a p = p at ha
    rw [Set.mem_ofPred_eq,map_inv]
    apply (shuffle p.length a).injective
    rw [perm_apply_inverse,ha]

theorem ordered_kernel : ordered m ≤ (shuffle m (α := α)).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  apply MonoidHom.mem_ker.mpr
  rw [map_pow,shuffle_gen,pow_two]
  exact Equiv.Perm.ext (switch_twice m i)

theorem ordered_le (p : List α) : ordered p.length ≤ colored p := by
  intro g hg
  have h := MonoidHom.mem_ker.mp (ordered_kernel (α := α) p.length hg)
  change shuffle p.length g p = p
  rw [h]
  rfl

instance colored_finiteIndex (p : List α) : (colored p).FiniteIndex :=
  Subgroup.finiteIndex_of_le (ordered_le p)
theorem pure_finite (p : List α) : (pure (colored p)).FiniteIndex :=
  pureIndex _

end LeanK6.ColoredSpheres.Braid.DiskBraids

