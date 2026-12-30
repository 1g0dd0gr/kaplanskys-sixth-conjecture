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

public import LeanK6.Rigidity.OrderedConfigurations.Wind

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

theorem rigid_reduced {x : Motion (m+1)} (h : Rigid x) : reduced m x = 1 := by
  apply Prod.ext
  · change omitLast m x.1 * middle m ^ (-(x.2 (Fin.last m)).toAdd) = 1
    rw [h.1,h.2,map_inv,omit_middle,inv_inv,zpow_neg_one,mul_inv_cancel]
  · funext i
    apply Multiplicative.toAdd.injective
    change (x.2 i.castSucc).toAdd + (x.2 (Fin.last m)).toAdd +
      2 * (wind (m+1) x.1).toAdd i.castSucc (Fin.last m) = 0
    rw [h.1,h.2,h.2,map_inv,toAdd_inv,Pi.neg_apply,Pi.neg_apply,
      winds_middle (Fin.castSucc_ne_last _)]
    omega

theorem pole_reduced (hm : 1 ≤ m) {x : Motion (m+1)}
    (h : Pole (Nat.succ_pos m) x) : reduced m x = 1 := by
  obtain ⟨u,e,v⟩ := h
  have k (j : Fin (m+1)) : (x.2 j).toAdd =
      if j = positions (m+1) u (Fin.last m) then -2 else 0 := v j
  apply Prod.ext
  · change omitLast m x.1 * middle m ^ (-(x.2 (Fin.last m)).toAdd) = 1
    rw [e,k,map_mul,map_inv,omit_middle,omit_at_last u hm]
    by_cases a : positions (m+1) u (Fin.last m) = Fin.last m
    · rw [ite_eq_left a,ite_eq_left a.symm]; group
    · rw [ite_eq_right a,ite_eq_right (Ne.symm a)]; group
  · funext i
    apply Multiplicative.toAdd.injective
    let l := Fin.last m
    have f : i.castSucc ≠ l := Fin.castSucc_ne_last _
    change (x.2 i.castSucc).toAdd + (x.2 l).toAdd +
      2 * (wind (m+1) x.1).toAdd i.castSucc l = 0
    rw [k,k,e,map_mul,map_inv,toAdd_mul,toAdd_inv,Pi.add_apply,Pi.neg_apply,Pi.add_apply,
      Pi.neg_apply,winds_middle f,winds_omit _ (by omega) f]
    change (if i.castSucc = positions _ u l then (-2:ℤ) else 0) +
        (if l = positions _ u l then -2 else 0) +
        2 * (-(if i.castSucc = positions _ u l ∨ l = positions _ u l then 0 else 1) + 1) = 0
    split_ifs <;> omega

def discard (r : ℕ) : ∀ n : ℕ, Twisted n r →* Twisted (n-1) r
  | 0 => 1
  | n+1 => project r n

def ignored (n r : ℕ) : Subgroup (Motion n) where
  carrier := {x | ∀ c : Disk n, discard r n (conjDisk r c (QuotientGroup.mk' _ x)) = 1}
  one_mem' c := by rw [map_one,map_one,map_one]
  mul_mem' hx hy c := by rw [map_mul,map_mul,map_mul,hx c,hy c,one_mul]
  inv_mem' hx c := by rw [map_inv,map_inv,map_inv,hx c,inv_one]

theorem ignored_rigid {x : Motion n} (h : Rigid x) : x ∈ ignored n r := by
  intro c
  cases n with
  | zero => rfl
  | succ n =>
    change project r n (QuotientGroup.mk' _ (conjMotion c x)) = 1
    rw [project_mk,rigid_reduced (rigid_conj c h),map_one]

theorem ignored_pole (hn : 2 ≤ n) {x : Motion n} (h : Pole (by omega) x) : x ∈ ignored n r := by
  intro c
  cases n with
  | zero => rfl
  | succ n =>
    change project r n (QuotientGroup.mk' _ (conjMotion c x)) = 1
    rw [project_mk,pole_reduced (by omega) (pole_conj c h),map_one]

theorem ignored_conj (c : Disk n) {x : Motion n} (h : x ∈ ignored n r) :
    conjMotion c x ∈ ignored n r := by
  intro g
  change discard r n (conjDisk r g (conjDisk r c (QuotientGroup.mk' _ x))) = 1
  have k := h (g*c)
  rw [conjDisk_mul,MonoidHom.comp_apply] at k
  exact k

theorem ignored_power {x : Motion n} (h : x ∈ turning n) : x ^ r ∈ ignored n r := by
  intro c
  have e : (QuotientGroup.mk' _ (x ^ r) : Twisted n r) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (LeanK6.PeriodMaps.OrderedPowers.relation _ _ h)
  rw [e,map_one,map_one]

end LeanK6.Divisibility.Ordered
end

