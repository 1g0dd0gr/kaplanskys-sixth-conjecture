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

public import LeanK6.Rigidity.CutMonodromy.CutConjugacy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open LocalSystems.Arithmetic.Curve

namespace LabeledCut
variable {n : ℕ}

theorem through_poles {G : Type*} [Group G] (φ : Motion n →* G)
    (full : φ (geoMotion n 0 n) = 1)
    (pole : ∀ k (hk : k < n), φ (poleMotion n k hk) = 1)
    (k : ℕ) (hk : k ≤ n) : φ (geoMotion n 0 k) = φ (geoMotion n k n) := by
  let u : Twisted n 0 →* G := Twisted.lift φ (fun _ _ => pow_zero _)
  induction hk using Nat.decreasingInduction with
  | self =>
    have empty : geoMotion n n n = 1 := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · change twist n n (n - n) = 1
        rw [Nat.sub_self]
        rfl
      · funext i
        exact ite_eq_right (by omega)
    rw [empty,map_one]
    exact full
  | of_succ k hk ih =>
    have e := congrArg u (pole_form (r := 0) k (show k < n from hk))
    rw [map_mul,map_mul,map_mul,map_inv,map_inv] at e
    change φ (geoMotion n 0 (k+1)) * (φ (geoMotion n 0 k))⁻¹ *
      (φ (geoMotion n k n) * (φ (geoMotion n (k+1) n))⁻¹) = φ (poleMotion n k hk) at e
    have c : Commute (φ (geoMotion n (k+1) n)) (φ (geoMotion n 0 k))⁻¹ :=
      ((geo_commute (Nat.zero_le _) (by omega) (Or.inr (by omega))).map u).symm.inv_right
    have d : Commute (φ (geoMotion n k n)) (φ (geoMotion n (k+1) n))⁻¹ :=
      ((geo_commute (by omega) le_rfl (Or.inl ⟨by omega,le_rfl⟩)).map u).inv_right
    rw [pole,ih,d.eq,c.eq,mul_assoc,mul_inv_cancel_left,inv_mul_eq_one] at e
    exact e

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

def push : Motion p.length →* FundamentalGroup (SphereSpace p h) (sphereBase p h y) :=
  (framedSpherePush p h y).comp (motionLift p)

theorem whole (c : Disk p.length) :
    push p h y (conjMotion c (geoMotion p.length 0 p.length)) = 1 := by
  have e : conjMotion c (geoMotion p.length 0 p.length) =
      (⟨twist p.length 0 p.length,twist_pure _ _ _⟩,(fullWind p)⁻¹) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change c * twist p.length 0 (p.length-0) * c⁻¹ = twist p.length 0 p.length
      rw [Nat.sub_zero,← (LeanK6.PeriodMaps.Puncture.Forget.full_central c).eq,
        mul_inv_cancel_right]
    · funext i
      exact ite_eq_left ⟨Nat.zero_le _,Fin.isLt _⟩
  have b : orderedIn p ⟨twist p.length 0 p.length,twist_pure _ _ _⟩ =
      LeanK6.ColoredSpheres.Braid.DiskBraids.full p := Subtype.ext rfl
  rw [e,push,MonoidHom.comp_apply,motionLift_mk,b,map_mul,map_inv,map_inv,
    full_braid_eq_wind,mul_inv_cancel]

theorem single_pole (c : Disk p.length) (k : ℕ) (hk : k < p.length) :
    push p h y (conjMotion c (poleMotion p.length k hk)) = 1 := by
  obtain ⟨a,ak,ab⟩ := exists_pole p.length (p.length-k-1) k (by omega)
  refine pole_kill p h y (positions p.length c ⟨k,hk⟩) (c*a) ?_ _ ?_ ?_
  · rw [map_mul,Equiv.Perm.mul_apply,ak]
  · change c * ((DiskBraids.over p.length 0 k * DiskBraids.under p.length 0 k) *
      (DiskBraids.under p.length k (p.length-k-1) * DiskBraids.over p.length k (p.length-k-1))) * c⁻¹ = _
    rw [← ab,← mul_assoc,← (LeanK6.PeriodMaps.Puncture.Forget.full_central c).eq]
    group
  · intro j
    change (if ((positions p.length c).symm j).val = k then Multiplicative.ofAdd (-2) else
      1 : Multiplicative ℤ).toAdd = _
    have e : ((positions p.length c).symm j).val = k ↔ j = positions p.length c ⟨k,hk⟩ := by
      rw [← Equiv.symm_apply_eq,Fin.ext_iff]
    simp only [e]
    split <;> rfl

theorem complementary (c : Disk p.length) (k : ℕ) (hk : k ≤ p.length) :
    push p h y (conjMotion c (geoMotion p.length 0 k)) =
      push p h y (conjMotion c (geoMotion p.length k p.length)) :=
  through_poles ((push p h y).comp (conjMotion c)) (whole p h y c)
    (single_pole p h y c) k hk

end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
