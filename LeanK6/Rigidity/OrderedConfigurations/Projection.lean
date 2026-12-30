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

public import LeanK6.Rigidity.OrderedConfigurations.Prefix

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

def middle (m : ℕ) : ordered m := ⟨twist m 0 m,twist_pure _ _ _⟩

theorem center (x : ordered m) : Commute (middle m) x :=
  Subtype.ext (full_central x.val).eq

theorem middle_round (m : ℕ) : middle m ∈ round m :=
  ⟨1,0,m,by omega,by simp [middle]⟩

def omitLast (m : ℕ) : ordered (m+1) →* ordered m where
  toFun x := ⟨_,carry_ordered (Fin.last m) x.property⟩
  map_one' := Subtype.ext (carry_one _)
  map_mul' x y := Subtype.ext (carry_pure x.property y.val _)

theorem omit_val (x : ordered (m+1)) :
    (omitLast m x).val = carry x.val (Fin.last m) := rfl

theorem omit_round (x : ordered (m+1)) (h : x ∈ round (m+1)) :
    ∃ y : ordered m, y ∈ round m ∧
      (omitLast m x = y ∨ omitLast m x = y * (middle m)⁻¹) := by
  obtain ⟨a,b,c⟩ := carry_round h (Fin.last m)
  exact ⟨a,b,c.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)⟩

theorem conjugate_full (h : m ≥ 1) (u : Disk (m+1)) :
    carry (u * twist (m+1) 0 m * u⁻¹) (Fin.last m) =
      if positions (m+1) u (Fin.last m) = Fin.last m then twist m 0 m else (twist m 0 m)⁻¹ := by
  rw [carry_conj u (twist_pure _ _ _)]
  let j := (positions (m+1) u)⁻¹ (Fin.last m)
  have hj : j = Fin.last m ↔ positions (m+1) u (Fin.last m) = Fin.last m :=
    Equiv.Perm.inv_eq_iff_eq.trans eq_comm
  split_ifs with e
  · change carry u _ * carry _ j * _ = _
    rw [hj.mpr e,carry_initial (by omega),← (full_central _).eq,mul_inv_cancel_right]
  · have ne := mt hj.mp e
    have lt : j.val < m := by
      by_contra! a
      exact ne (Fin.ext (by rw [Fin.val_last]; omega))
    have s : IsConj (twist m (m-1) (m-(m-1)) * (twist m 0 m)⁻¹)
        (carry (twist (m+1) 0 (m-1+1)) ⟨j.val,by omega⟩) :=
      inside (by omega) (by omega)
    rw [show m-(m-1) = 1 by omega,show m-1+1 = m by omega] at s
    have one : twist m (m-1) 1 = 1 := by simp [twist,under,over]
    rw [one,one_mul] at s
    obtain ⟨v,hv⟩ := isConj_iff.mp s
    rw [← (full_central v).inv_left.eq,mul_inv_cancel_right] at hv
    change carry u _ * carry _ j * _ = _
    rw [← hv,← (full_central _).inv_left.eq,mul_inv_cancel_right]

theorem omit_middle (m : ℕ) : omitLast m (middle (m+1)) = (middle m)⁻¹ := by
  have s := inside (m:=m) (t:=m) (q:=m) le_rfl le_rfl
  rw [Nat.sub_self,twist,one_mul] at s
  obtain ⟨w,f⟩ := isConj_iff.mp s
  rw [← (full_central w).inv_left.eq,mul_inv_cancel_right] at f
  exact Subtype.ext f.symm

def reduced (m : ℕ) : Motion (m+1) →* Motion m where
  toFun x :=
    (omitLast m x.1 * middle m ^ (-(x.2 (Fin.last m)).toAdd),
      fun i => Multiplicative.ofAdd ((x.2 i.castSucc).toAdd + (x.2 (Fin.last m)).toAdd +
        2 * (wind (m+1) x.1).toAdd i.castSucc (Fin.last m)))
  map_one' := by
    apply Prod.ext
    · change omitLast m 1 * middle m ^ (-(0:ℤ)) = 1
      rw [map_one,neg_zero,zpow_zero,one_mul]
    · funext i
      apply Multiplicative.toAdd.injective
      change (0:ℤ) + 0 + 2 * (wind (m+1) 1).toAdd i.castSucc (Fin.last m) = 0
      rw [map_one]
      rfl
  map_mul' x y := by
    apply Prod.ext
    · let j := Fin.last m
      change omitLast m (x.1*y.1) * middle m ^ (-((x.2 j).toAdd + (y.2 j).toAdd)) =
        omitLast m x.1 * middle m ^ (-(x.2 j).toAdd) *
        (omitLast m y.1 * middle m ^ (-(y.2 j).toAdd))
      rw [map_mul,neg_add,zpow_add,← mul_assoc,← mul_assoc,
        mul_assoc (omitLast m x.1) (omitLast m y.1),mul_assoc (omitLast m x.1) (_ ^ _),
        ((center (omitLast m y.1)).zpow_left _).eq]
    · funext i
      apply Multiplicative.toAdd.injective
      let j := Fin.last m
      change ((x.2 i.castSucc).toAdd+(y.2 i.castSucc).toAdd) +
        ((x.2 j).toAdd+(y.2 j).toAdd) + 2 * (wind (m+1) (x.1*y.1)).toAdd i.castSucc j =
        (x.2 i.castSucc).toAdd + (x.2 j).toAdd + 2 * (wind (m+1) x.1).toAdd i.castSucc j +
        ((y.2 i.castSucc).toAdd + (y.2 j).toAdd + 2 * (wind (m+1) y.1).toAdd i.castSucc j)
      rw [map_mul,toAdd_mul,Pi.add_apply,Pi.add_apply]
      omega

end LeanK6.Divisibility.Ordered
end

