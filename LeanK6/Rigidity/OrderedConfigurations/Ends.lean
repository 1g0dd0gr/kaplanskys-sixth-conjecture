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

public import LeanK6.Rigidity.OrderedConfigurations.Action

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

variable {l t : ℕ}

theorem carry_rec (f : Disk m →* Disk (m+1)) (k : Fin (m+1))
    (ha : ∀ i : ℕ, i+1 < m →
      (positions (m+1) (f (gen m i)))⁻¹ k = k ∧ carry (f (gen m i)) k = gen m i) (x : Disk m) :
    (positions (m+1) (f x))⁻¹ k = k ∧ carry (f x) k = x := by
  induction x using disk_induction with
  | one => rw [map_one,map_one,carry_one]; exact ⟨rfl,rfl⟩
  | atom i =>
    by_cases hi : i+1 < m
    · exact ha i hi
    rw [(relations _).small i (by omega),map_one,map_one,carry_one]
    exact ⟨rfl,rfl⟩
  | mul x y hx hy =>
    rw [map_mul,carry_mul,hx.1,hx.2,hy.2,map_mul,mul_inv_rev,Equiv.Perm.mul_apply,hx.1,hy.1]
    exact ⟨rfl,rfl⟩
  | inv x hx =>
    rw [map_inv,map_inv,inv_inv]
    have c := carry_mul (f x) (f x)⁻¹ k
    rw [mul_inv_cancel,carry_one,hx.1,hx.2] at c
    exact ⟨(Equiv.Perm.inv_eq_iff_eq.mp hx.1).symm,eq_inv_of_mul_eq_one_right c.symm⟩

theorem carry_pad (x : Disk m) :
    carry (pad (Nat.le_succ m) x) (Fin.last m) = x := by
  refine (carry_rec _ _ ?_ x).2
  intro i hi
  have hj : i < m := by omega
  rw [pad_gen _ _ hi,carry_generator hj,Fin.val_last,weight_after hi]
  refine ⟨Fin.ext ?_,rfl⟩
  rw [step_index hj,Fin.val_last,jump_other (by omega) (by omega)]

theorem carry_up (x : Disk m) : carry (up m x) 0 = x := by
  refine (carry_rec _ _ ?_ x).2
  intro i hi
  rw [up_gen,carry_generator hi,Fin.val_zero,weight_before (by omega),Nat.add_sub_cancel]
  refine ⟨Fin.ext ?_,rfl⟩
  rw [step_index hi,Fin.val_zero,jump_other (by omega) (by omega)]

theorem carry_initial (h : l+t ≤ m) :
    carry (twist (m+1) l t) (Fin.last m) = twist m l t := by
  rw [← pad_twist (Nat.le_succ m) _ _ h,carry_pad]

theorem under_index (h : t ≤ m) :
    ((positions (m+1) (under (m+1) 0 t))⁻¹ (0 : Fin (m+1))).val = t := by
  induction t with
  | zero => rw [under,map_one]; rfl
  | succ t ih =>
    rw [under_last,Nat.zero_add,map_mul,mul_inv_rev,Equiv.Perm.mul_apply,
      step_index (by omega : t < m),ih (by omega),jump_at]

theorem carry_under (h : t ≤ m) :
    carry (under (m+1) 0 t) 0 = (twist m 0 t)⁻¹ := by
  induction t with
  | zero => rw [under,carry_one,twist,inv_one]
  | succ t ih =>
    have ht : t < m := by omega
    rw [under_last,Nat.zero_add,carry_mul,ih ht.le,carry_generator ht,under_index ht.le,
      weight_left,left_split ht,inv_mul_cancel_left]

theorem carry_over (j : Fin (m+1)) (h : j.val = t) :
    carry (over (m+1) 0 t) j = twist m t (m-t) * (twist m 0 m)⁻¹ := by
  induction t generalizing j with
  | zero => rw [over,carry_one,Nat.sub_zero,mul_inv_cancel]
  | succ t ih =>
    have ht : t < m := by omega
    rw [over_last,Nat.zero_add,carry_mul,carry_generator ht,h,weight_right,
      ih _ (by rw [step_index ht,h,jump_next]),right_split ht,show m-(t+1) = m-t-1 by omega,
      mul_assoc,inv_mul_cancel_left]

theorem complementary (h : t ≤ m) :
    carry (twist (m+1) 0 (t+1)) 0 = twist m t (m-t) * (twist m 0 m)⁻¹ := by
  have c : Commute (twist m 0 t) (twist m t (m-t)) :=
    commute_twist fun i hi _ =>
      (commute_twist fun j _ hj => ((relations m).far j i (by omega)).symm).symm
  rw [twist,carry_pure (around_pure _ _ _),carry_mul,carry_under h,
    carry_over _ (under_index h),← up_twist,carry_up,mul_assoc,
    (c.mul_right (full_central _).symm.inv_right).eq.symm,inv_mul_cancel_left]

end LeanK6.Divisibility.Ordered
end

