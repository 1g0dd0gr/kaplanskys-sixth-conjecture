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

public import LeanK6.ColoredSpheres.Cabling.Blocks
public import LeanK6.ColoredSpheres.RibbonOperators.BlockTracks

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-! §4.2. Moving the last list of leaves to the front. The positive
exchange of two blocks carries the twists about marks of each block to
the twists about the same marks in their new places. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Equiv

section Carry
variable {n r : ℕ} {v : Disk n}

theorem carry_under {x x' t : ℕ} (h : ∀ j, j < t → v * gen n (x+j) = gen n (x'+j) * v) :
    v * under n x t = under n x' t * v := by
  induction t generalizing x x' with
  | zero => simp only [under,mul_one,one_mul]
  | succ t ih =>
    have e := h 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero] at e
    have i := ih (x := x+1) (x' := x'+1) fun j hj => by
      have := h (j+1) (by omega)
      rwa [show x+(j+1) = x+1+j by omega,show x'+(j+1) = x'+1+j by omega] at this
    rw [under,under,← mul_assoc,e,mul_assoc,i,mul_assoc]

theorem carry_over {x x' t : ℕ} (h : ∀ j, j < t → v * gen n (x+j) = gen n (x'+j) * v) :
    v * over n x t = over n x' t * v := by
  induction t generalizing x x' with
  | zero => simp only [over,mul_one,one_mul]
  | succ t ih =>
    have e := h 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero] at e
    have i := ih (x := x+1) (x' := x'+1) fun j hj => by
      have := h (j+1) (by omega)
      rwa [show x+(j+1) = x+1+j by omega,show x'+(j+1) = x'+1+j by omega] at this
    rw [over,over,← mul_assoc,i,mul_assoc,e,mul_assoc]

theorem carry_twist {x x' t : ℕ} (h : ∀ j, j+1 < t → v * gen n (x+j) = gen n (x'+j) * v) :
    v * twist n x t = twist n x' t * v := by
  induction t generalizing x x' with
  | zero => simp only [twist,mul_one,one_mul]
  | succ t ih =>
    have i := ih (x := x+1) (x' := x'+1) fun j hj => by
      have := h (j+1) (by omega)
      rwa [show x+(j+1) = x+1+j by omega,show x'+(j+1) = x'+1+j by omega] at this
    have hu := carry_under (v := v) (x := x) (x' := x') (t := t) fun j hj => h j (by omega)
    have ho := carry_over (v := v) (x := x) (x' := x') (t := t) fun j hj => h j (by omega)
    rw [twist,twist,← mul_assoc,← mul_assoc,hu,mul_assoc (under n x' t),ho,← mul_assoc,
      mul_assoc _ v,i,← mul_assoc]

theorem place_positions (g : Disk n) (k : Fin n) : place n g k.val = (positions n g k).val := by
  induction g using disk_induction generalizing k with
  | one => rw [map_one,map_one]; rfl
  | atom i =>
    by_cases hi : i+1 < n
    · let e : Edge n := ⟨i,hi⟩
      rw [place_gen hi,show positions n (gen n i) = e.s from edge_project e,Edge.s]
      have l : e.l.val = i := rfl
      have r : e.r.val = i+1 := rfl
      by_cases h₁ : k = e.l
      · subst h₁; rw [l,swap_apply_left,swap_apply_left,r]
      by_cases h₂ : k = e.r
      · subst h₂; rw [r,swap_apply_right,swap_apply_right,l]
      rw [swap_apply_of_ne_of_ne h₁ h₂,swap_apply_of_ne_of_ne]
      · exact fun h => h₁ (Fin.ext h)
      · exact fun h => h₂ (Fin.ext h)
    · rw [(relations n).small i (by omega),map_one,map_one]; rfl
  | inv g ih =>
    have e := ih ((positions n g⁻¹) k)
    have z : positions n g (positions n g⁻¹ k) = k := by
      rw [map_inv]; exact (positions n g).apply_symm_apply k
    rw [z] at e
    rw [← e,map_inv]
    exact (place n g).symm_apply_apply _
  | mul g h hg hh =>
    rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,hh,hg]

/-- A braid which carries a block of marks to another place carries the
twists about its marks. -/
theorem conj_geo_carry {x y x' : ℕ} (hxy : x ≤ y) (hy : y ≤ n)
    (hg : ∀ j, x+j+1 < y → v * gen n (x+j) = gen n (x'+j) * v)
    (hp : ∀ j, x+j < y → place n v (x+j) = x'+j) :
    conjDisk r v (geo r n x y) = geo r n x' (x'+(y-x)) := by
  rw [geo,conjDisk_mk]
  refine congrArg _ (Prod.ext (Subtype.ext ?_) ?_)
  · change v * twist n x (y-x) * v⁻¹ = twist n x' (x'+(y-x)-x')
    rw [mul_inv_eq_iff_eq_mul,Nat.add_sub_cancel_left]
    exact carry_twist fun j hj => hg j (by omega)
  · funext k
    change span n x y ((positions n v).symm k) = span n x' (x'+(y-x)) k
    have key : (x ≤ ((positions n v).symm k).val ∧ ((positions n v).symm k).val < y) ↔
        (x' ≤ k.val ∧ k.val < x'+(y-x)) := by
      constructor
      · rintro ⟨h₁,h₂⟩
        have e := place_positions v ((positions n v).symm k)
        rw [Equiv.apply_symm_apply] at e
        have p := hp (((positions n v).symm k).val-x) (by omega)
        rw [show x+(((positions n v).symm k).val-x) = ((positions n v).symm k).val by omega,e] at p
        omega
      · rintro ⟨h₁,h₂⟩
        have p := hp (k.val-x') (by omega)
        let j : Fin n := ⟨x+(k.val-x'),by omega⟩
        have e := place_positions v j
        have : positions n v j = k := by
          apply Fin.ext
          rw [← e]
          change place n v (x+(k.val-x')) = _
          omega
        rw [← this,Equiv.symm_apply_apply]
        change x ≤ x+(k.val-x') ∧ x+(k.val-x') < y
        omega
    unfold span
    exact if_congr key rfl rfl

end Carry

section Pass

theorem up_far {n : ℕ} (g : Disk n) : Commute (gen (n+2) 0) (DiskBraids.up (n+1) (DiskBraids.up n g)) := by
  induction g using disk_induction with
  | one => rw [map_one,map_one]; exact Commute.one_right _
  | atom i => rw [up_gen,up_gen]; exact (relations (n+2)).far 0 (i+1+1) (by omega)
  | inv g h => rw [map_inv,map_inv]; exact h.inv_right
  | mul g h hg hh => rw [map_mul,map_mul]; exact hg.mul_right hh

theorem place_up {n : ℕ} (g : Disk n) :
    place (n+1) (DiskBraids.up n g) 0 = 0 ∧ ∀ k, place (n+1) (DiskBraids.up n g) (k+1) = place n g k + 1 := by
  induction g using disk_induction with
  | one => rw [map_one,map_one,map_one]; exact ⟨rfl,fun _ => rfl⟩
  | atom i =>
    rw [up_gen]
    by_cases hi : i+1 < n
    · rw [place_gen hi,place_gen (by omega)]
      refine ⟨swap_apply_of_ne_of_ne (by omega) (by omega),fun k => ?_⟩
      by_cases h₁ : k = i
      · subst h₁; rw [swap_apply_left,swap_apply_left]
      by_cases h₂ : k = i+1
      · subst h₂; rw [swap_apply_right,swap_apply_right]
      rw [swap_apply_of_ne_of_ne h₁ h₂,swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rw [(relations n).small i (by omega),(relations (n+1)).small (i+1) (by omega),map_one,map_one]
      exact ⟨rfl,fun _ => rfl⟩
  | inv g h =>
    rw [map_inv,map_inv,map_inv]
    refine ⟨Perm.inv_eq_iff_eq.mpr h.1.symm,fun k => Perm.inv_eq_iff_eq.mpr ?_⟩
    rw [h.2]
    exact congrArg (·+1) ((place n g).apply_symm_apply k).symm
  | mul g h hg hh =>
    rw [map_mul,map_mul,map_mul]
    refine ⟨?_,fun k => ?_⟩
    · rw [Perm.mul_apply,hh.1,hg.1]
    · rw [Perm.mul_apply,hh.2,hg.2]; rfl

/-- Two strands pass over a block together. -/
theorem double_over {n l t : ℕ} (h : l+t+1 < n) :
    over n l t * over n (l+1) t * gen n l = gen n (l+t) * (over n l t * over n (l+1) t) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have := cable_inner (over m l t) (l+t)
  rwa [cable_over_last (by omega),place_over_last (by omega)] at this

/-- §4.2. The exchange of a block of a marks with the b marks behind it. -/
theorem block_pass {b a n : ℕ} {v : Disk n} (h : BlockTrack b a n v) :
    n = a+b ∧ (∀ j, j+1 < a → v * gen n j = gen n (b+j) * v) ∧
      (∀ j, j+1 < b → v * gen n (a+j) = gen n j * v) ∧
      (∀ j, j < a → place n v j = b+j) ∧ (∀ j, j < b → place n v (a+j) = j) := by
  induction h with
  | nil =>
    refine ⟨(Nat.zero_add b).symm,fun j hj => by omega,fun j _ => ?_,fun j hj => by omega,
      fun j _ => ?_⟩
    · rw [one_mul,mul_one,Nat.zero_add]
    · rw [map_one,Nat.zero_add]; rfl
  | @step a n g hg h ih =>
    obtain ⟨size,h₁,h₂,p₁,p₂⟩ := ih
    have po : pad h (over (b+1) 0 b) = over (n+1) 0 b := pad_over h 0 b (by omega)
    rw [po]
    refine ⟨by omega,?_,?_,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        cases hg with
        | nil => omega
        | @step a n g hg h' =>
          have po' : pad h' (over (b+1) 0 b) = over (n+1) 0 b := pad_over h' 0 b (by omega)
          rw [po',map_mul,up_over,mul_assoc,mul_assoc,← (up_far g).eq]
          have d := double_over (n := n+2) (l := 0) (t := b) (by omega)
          rw [show 0+b = b by omega] at d
          rw [show b+0 = b from rfl,← mul_assoc (over (n+1+1) 0 b),← mul_assoc (over (n+1+1) 0 b * _),d]
          simp only [mul_assoc]
      | succ j =>
        have e := congrArg (DiskBraids.up n) (h₁ j (by omega))
        rw [map_mul,map_mul,up_gen,up_gen] at e
        have c : Commute (gen (n+1) (b+j+1)) (over (n+1) 0 b) :=
          commute_over fun i _ hi => ((relations (n+1)).far i (b+j+1) (by omega)).symm
        rw [mul_assoc,e,← mul_assoc,← c.eq,mul_assoc]
        rfl
    · intro j hj
      have e := congrArg (DiskBraids.up n) (h₂ j hj)
      rw [map_mul,map_mul,up_gen,up_gen] at e
      have s := over_shift (m := n+1) (l := 0) (t := b) (i := j) (by omega) (by omega) (by omega)
      rw [show a+1+j = a+j+1 by omega,mul_assoc,e,← mul_assoc,s,mul_assoc]
    · intro j hj
      rw [map_mul,Perm.mul_apply]
      cases j with
      | zero =>
        rw [(place_up g).1]
        have q := place_over_last (m := n+1) (l := 0) (t := b) (by omega)
        rw [Nat.zero_add] at q
        exact (Perm.inv_eq_iff_eq.mp q).symm
      | succ j =>
        rw [(place_up g).2,p₁ j (by omega)]
        have q := place_over_high (m := n+1) (l := 0) (t := b) (j := b+j+1) (by omega) (by omega)
        exact (Perm.inv_eq_iff_eq.mp q).symm
    · intro j hj
      rw [map_mul,Perm.mul_apply,show a+1+j = a+j+1 by omega,(place_up g).2,p₂ j hj]
      have q := place_over_mid (m := n+1) (l := 0) (t := b) (j := j) (by omega) (by omega) (by omega)
      exact (Perm.inv_eq_iff_eq.mp q).symm

variable {r : ℕ}

theorem pass_front {b a n : ℕ} {v : Disk n} (h : BlockTrack b a n v) {x y : ℕ} (hxy : x ≤ y)
    (hy : y ≤ a) : conjDisk r v (geo r n x y) = geo r n (b+x) (b+y) := by
  obtain ⟨size,h₁,-,p₁,-⟩ := block_pass h
  have e := conj_geo_carry (r := r) (v := v) (x := x) (y := y) (x' := b+x) hxy (by omega)
    (fun j hj => by rw [h₁ (x+j) (by omega),Nat.add_assoc])
    (fun j hj => by rw [p₁ (x+j) (by omega),Nat.add_assoc])
  rwa [show b+x+(y-x) = b+y by omega] at e

theorem pass_back {b a n : ℕ} {v : Disk n} (h : BlockTrack b a n v) {x y : ℕ} (hxy : x ≤ y)
    (hy : y ≤ b) : conjDisk r v (geo r n (a+x) (a+y)) = geo r n x y := by
  obtain ⟨size,-,h₂,-,p₂⟩ := block_pass h
  have e := conj_geo_carry (r := r) (v := v) (x := a+x) (y := a+y) (x' := x) (by omega) (by omega)
    (fun j hj => by rw [Nat.add_assoc,h₂ (x+j) (by omega)])
    (fun j hj => by rw [Nat.add_assoc,p₂ (x+j) (by omega)])
  rwa [show x+(a+y-(a+x)) = y by omega] at e

end Pass
end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
