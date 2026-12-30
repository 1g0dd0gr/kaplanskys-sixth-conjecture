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

public import LeanK6.Moduli.MarkedSpheres.BranchRoots
public import LeanK6.ColoredSpheres.Cabling.Position

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r]

def angle (r : ℕ) [NeZero r] : Four.Root r ≃* Phase r :=
  MulEquiv.ofBijective (rootHom r (generator r)
    (Subtype.ext ((mem_rootsOfUnity _ _).mp (generator r).property))) (by
      constructor
      · intro x y e
        obtain ⟨a,ha⟩ := ZMod.intCast_surjective (x / y).toAdd
        have eq : Multiplicative.ofAdd (a : ZMod r) = x / y := by rw [ha]; rfl
        have d : generator r ^ a = 1 := by rw [← rootHom_power r _ (Subtype.ext
          ((mem_rootsOfUnity _ _).mp (generator r).property)),eq,map_div,e,div_self']
        have t : turn r ^ (2*a) = 1 :=
          (zpow_mul (turn r) 2 a).trans (congrArg Subtype.val d)
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd a r).mpr (turn_kernel a t)
        apply div_eq_one.mp
        rw [← eq,h]; rfl
      · intro z
        obtain ⟨a,rfl⟩ := generated z
        exact ⟨_,rootHom_power r _ _ a⟩)

theorem angle_one :
    angle r (Multiplicative.ofAdd 1) = generator r :=
  rootHom_one r (generator r)
    (Subtype.ext ((mem_rootsOfUnity _ _).mp (generator r).property))

theorem twist_still {l t : ℕ} (hl : l+t ≤ m) (pos : 1 ≤ t) (ht : t ≤ 1 ∨ t = m)
    (p : Labelled m r) : twist m l t • p = p := by
  obtain ⟨y,hy,hc⟩ := exists_collapsed (r:=r) hl pos
  have h := (paving m r).lift_unique (Labelled.isCoveringMap (m:=m) (r:=r))
    (continuous_const_smul (twist m l t)) continuous_id (fun q => by
      change (twist m l t • q).proj = q.proj
      rw [Labelled.smul_proj, twist_trivial hl ht])
    (x₀:=lifted y) (lifted_fixed hy hl hc)
  exact congrFun h p

def atMark (r : ℕ) (i : Option (Fin m)) : Four.Root r →* Twisted m r :=
  i.elim (rootHom r (geo r m 0 m) (geo_power (Nat.zero_le _) le_rfl)) fun j =>
    rootHom r (geo r m j.val (j.val+1)) (geo_power (Nat.le_succ _) j.isLt)

omit [NeZero r] in
theorem atMark_finite (i : Fin m) :
    atMark r (some i) (Multiplicative.ofAdd 1) = geo r m i.val (i.val+1) :=
  rootHom_one r _ (geo_power (Nat.le_succ _) i.isLt)

omit [NeZero r] in
theorem atMark_outer :
    atMark r (none : Option (Fin m)) (Multiplicative.ofAdd 1) = geo r m 0 m :=
  rootHom_one r _ (geo_power (Nat.zero_le _) le_rfl)


omit [NeZero r] in
theorem atMark_center (i : Option (Fin m)) (z : Four.Root r) :
    atMark r i z ∈ Subgroup.center (Twisted m r) := by
  cases i with
  | none => exact rootHom_center _ (geo_power (Nat.zero_le _) le_rfl) (geo_center_full _) z
  | some j =>
      exact rootHom_center _ (geo_power (Nat.le_succ _) j.isLt) (geo_center_single _ _) z

theorem atMark_fixed (hm : 2 ≤ m) (p : Labelled m r) (i : Option (Fin m)) (z : Four.Root r) :
    atMark r i z • p = p := by
  obtain ⟨a,rfl⟩ := root_exists z
  rw [map_zpow]
  apply MulAction.mem_stabilizer_iff.mp
  apply Subgroup.zpow_mem
  rw [MulAction.mem_stabilizer_iff]
  cases i with
  | none =>
    rw [atMark_outer,Labelled.geo_smul,Nat.sub_zero]
    exact twist_still (by omega) (by omega) (.inr rfl) p
  | some j =>
    rw [atMark_finite,Labelled.geo_smul, Nat.add_sub_cancel_left]
    exact twist_still j.isLt le_rfl (.inl le_rfl) p

def markRotation (hm : 2 ≤ m) (p : Labelled m r) (i : Option (Fin m)) :
    Four.Root r →* Automorphisms p :=
  (atMark r i).codRestrict _ (atMark_fixed hm p i)

end LeanK6.Divisibility.Moduli
end
