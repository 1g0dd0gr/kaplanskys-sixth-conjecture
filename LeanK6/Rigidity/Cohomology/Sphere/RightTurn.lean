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

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The conjugation identity for the positive shift of a full twist. -/
noncomputable section
namespace LeanK6.PeriodMaps.Rectangle
open LeanK6.ColoredSpheres.Braid.DiskBraids
variable (m l a b : ℕ)

theorem over_add : over m l (a+b) = over m (l+a) b * over m l a := by
  induction a generalizing l with
  | zero => simp [over]
  | succ a ih =>
    rw [Nat.succ_add,over,ih,over,mul_assoc,show l+1+a=l+(a+1) by omega]

end LeanK6.PeriodMaps.Rectangle

namespace LeanK6.PeriodMaps.Puncture
open LeanK6.ColoredSpheres.Braid.DiskBraids

theorem over_step (m i : ℕ) : over m 0 (i+1) = gen m i * over m 0 i := by
  rw [Rectangle.over_add,over,over,one_mul,Nat.zero_add]

end LeanK6.PeriodMaps.Puncture

namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Ordered.Cluster
open LeanK6.ColoredSpheres.Braid DiskBraids LeanK6.PeriodMaps.Puncture
set_option maxHeartbeats 970000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 110000

variable {m i t l : ℕ}

theorem move_row (g : Disk m)
    (h : ∀ j, l ≤ j → j < l+t → MulAut.conj g (gen m (j+1)) = gen m j) :
    MulAut.conj g (DiskBraids.under m (l+1) t) = DiskBraids.under m l t ∧
    MulAut.conj g (DiskBraids.over m (l+1) t) = DiskBraids.over m l t := by
  induction t generalizing l with
  | zero => simp [DiskBraids.under, DiskBraids.over]
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (l:=l+1) (fun j _ _ => h j (by omega) (by omega))
    constructor
    · rw [DiskBraids.under,map_mul,h l le_rfl (by omega),a,DiskBraids.under]
    rw [DiskBraids.over,map_mul,b,h l le_rfl (by omega),DiskBraids.over]

theorem move_twist (g : Disk m)
    (h : ∀ j, l ≤ j → j+1 < l+t → MulAut.conj g (gen m (j+1)) = gen m j) :
    MulAut.conj g (twist m (l+1) t) = twist m l t := by
  induction t generalizing l with
  | zero => rw [twist,map_one,twist]
  | succ t ih =>
    obtain ⟨a,b⟩ := move_row (l:=l) (t:=t) g (fun j hj _ => h j hj (by omega))
    rw [twist,map_mul,map_mul,a,b,
      ih (l:=l+1) (fun j _ _ => h j (by omega) (by omega)),twist]

theorem right_twist (hi : i < m) (ht : t ≤ i) :
    (DiskBraids.over m 0 i)⁻¹ * twist m 0 t * DiskBraids.over m 0 i = twist m 1 t := by
  induction i,ht using Nat.le_induction with
  | base =>
    have b : MulAut.conj (DiskBraids.over m 0 t) (twist m (0+1) t) = twist m 0 t := by
      apply move_twist
      intro j hj ht
      rw [MulAut.conj_apply,over_shift (by omega) hj ht,mul_inv_cancel_right]
    rw [← b,MulAut.conj_apply]
    group
  | succ i ht ih =>
    have c : Commute (gen m i) (twist m 0 t) :=
      commute_twist fun j _ hj => ((LeanK6.ColoredSpheres.Braid.DiskBraids.relations m).far j i (by omega)).symm
    rw [over_step,mul_inv_rev,mul_assoc _ (gen _ _)⁻¹,c.inv_left.eq]
    simpa only [mul_assoc,inv_mul_cancel_left] using ih (by omega)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Ordered.Cluster
