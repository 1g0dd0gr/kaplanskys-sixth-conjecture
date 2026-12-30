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

public import LeanK6.ColoredSpheres.RibbonOperators.Color

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Full twist conjugates generate the ordered subgroup -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids

variable {G : Type*} [Group G] (m : ℕ)

def up : Disk m →* Disk (m+1) :=
  (show Relations m (fun i => gen (m+1) (i+1)) from (relations (m+1)).tail).lift

@[simp] theorem up_gen (i : ℕ) : up m (gen m i) = gen (m+1) (i+1) :=
  Relations.lift_gen _ _

def over : ℕ → ℕ → Disk m
  | _, 0 => 1
  | l, t+1 => over (l+1) t * gen m l

def under : ℕ → ℕ → Disk m
  | _, 0 => 1
  | l, t+1 => gen m l * under (l+1) t

def twist : ℕ → ℕ → Disk m
  | _, 0 => 1
  | l, t+1 => under m l t * over m l t * twist (l+1) t

@[simp] theorem up_over (l t : ℕ) : up m (over m l t) = over (m+1) (l+1) t := by
  induction t generalizing l with
  | zero => simp [over]
  | succ t ih => rw [over,map_mul,up_gen,ih,over]

@[simp] theorem up_under (l t : ℕ) : up m (under m l t) = under (m+1) (l+1) t := by
  induction t generalizing l with
  | zero => simp [under]
  | succ t ih => rw [under,map_mul,up_gen,ih,under]

@[simp] theorem up_twist (l t : ℕ) : up m (twist m l t) = twist (m+1) (l+1) t := by
  induction t generalizing l with
  | zero => simp [twist]
  | succ t ih => rw [twist,map_mul,map_mul,up_over,up_under,ih,twist]

theorem around_pure (l t : ℕ) : under m l t * over m l t ∈ ordered m := by
  induction t generalizing l with
  | zero => simp [over,under]
  | succ t ih =>
    have hn := (orderedNormal (m := m)).conj_mem
      _ (ih (l+1)) (gen m l)
    have h := (ordered m).mul_mem hn (gen_sq (m := m) l)
    simpa only [under,over,pow_two,mul_assoc,inv_mul_cancel_left] using h

theorem twist_pure (l t : ℕ) : twist m l t ∈ ordered m := by
  induction t generalizing l with
  | zero => simp [twist]
  | succ t ih =>
    rw [twist]
    exact (ordered m).mul_mem (around_pure _ _ _) (ih _)

theorem twist_two (l : ℕ) : twist m l 2 = gen m l ^ 2 := by
  simp [twist,under,over,pow_two]

variable {α : Type*} (p : List α)

def turns : Set (colored p) :=
  {u | ∃ (g : Disk p.length) (l t : ℕ), l+t ≤ p.length ∧
    u.val = g⁻¹ * twist p.length l t * g}

theorem turns_pure : turns p ⊆ pure (colored p) := by
  rintro u ⟨g,l,t,_,he⟩
  change u.val ∈ ordered p.length
  rw [he]
  simpa only [inv_inv] using (orderedNormal (m := p.length)).conj_mem _ (twist_pure p.length l t) g⁻¹

theorem turns_normal (u : colored p) (hu : u ∈ turns p) (g : colored p) :
    g*u*g⁻¹ ∈ turns p := by
  obtain ⟨a,l,t,ht,he⟩ := hu
  exact ⟨a*g.val⁻¹,l,t,ht,by simp only [Subgroup.coe_mul,Subgroup.coe_inv,he,
    mul_inv_rev,inv_inv,mul_assoc]⟩

def cut (l t : ℕ) : colored p :=
  ⟨twist p.length l t,ordered_le p (twist_pure _ _ _)⟩

theorem cut_mem (l t : ℕ) (h : l+t ≤ p.length) :
    cut p l t ∈ turns p := ⟨1,l,t,h,by simp [cut]⟩

def full : colored p := cut p 0 p.length

def complement (i : α) (p : List α) : colored (i::p) := cut (i::p) 1 p.length

def around (i : α) (p : List α) : colored (i::p) :=
  full (i::p) * (complement i p)⁻¹

theorem full_mem : full p ∈ turns p := cut_mem _ _ _ (by omega)
theorem complement_mem (i : α) (p : List α) : complement i p ∈ turns (i::p) :=
  cut_mem _ _ _ (by simp; omega)

theorem around_val (i : α) (p : List α) :
    (around i p).val = under (i::p).length 0 p.length * over (i::p).length 0 p.length := by
  change twist (i::p).length 0 (p.length+1) * (twist (i::p).length 1 p.length)⁻¹ = _
  rw [twist,mul_inv_cancel_right]

theorem pair_subset : (colored p).subtype ⁻¹' twoTurns p.length ⊆ turns p := by
  intro u hu
  obtain ⟨_,⟨i,rfl⟩,h⟩ := Group.mem_conjugatesOfSet_iff.mp hu
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  change g * gen p.length i ^ 2 * g⁻¹ = u.val at hg
  by_cases hi : i+1 < p.length
  · exact ⟨g⁻¹,i,2,by omega,by rw [inv_inv,twist_two,hg]⟩
  · exact ⟨1,0,0,by omega,by rw [← hg,(relations p.length).small i (by omega)]; simp [twist]⟩

theorem turns_generate : Subgroup.closure (turns p) = pure (colored p) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr (turns_pure p)) ?_
  let K := (Subgroup.closure (turns p)).map (colored p).subtype
  have he : ordered p.length ≤ K := by
    change Subgroup.closure (twoTurns p.length) ≤ K
    rw [Subgroup.closure_le]
    intro a ha
    have ha' : a ∈ ordered p.length := Subgroup.subset_closure ha
    let u : colored p := ⟨a,ordered_le p ha'⟩
    exact ⟨u,Subgroup.subset_closure (pair_subset p (show u ∈ _ from ha)),rfl⟩
  intro u hu
  obtain ⟨v,hv,hvu⟩ := he hu
  exact (show v = u from Subtype.ext hvu) ▸ hv
end LeanK6.ColoredSpheres.Braid.DiskBraids

