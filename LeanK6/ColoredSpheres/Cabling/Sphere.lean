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

public import LeanK6.ColoredSpheres.Cabling.Pole
public import LeanK6.ColoredSpheres.Cabling.Conjugate
public import LeanK6.Rigidity.Cohomology.Sphere.BoundaryStable
public import LeanK6.Rigidity.SphereComparisons.High

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §4.1. Closing the disk to the sphere. The group of ordered motions
in a disk modulo the powers of twists maps to the group of the sphere
with the same marks. A full turn of the disk becomes trivial, and the
twists about complementary disks agree. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Latitude
set_option maxHeartbeats 900000

section Disk
variable {α : Type*} (p : List α)

/-- An ordered motion preserves every colouring of the marks. -/
def orderedIn : ordered p.length →* colored p where
  toFun b := ⟨b.val,by
    rw [colors]
    change positions p.length b.val ∈ young p.get
    rw [ordered_positions b.property]
    exact Subgroup.one_mem _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ordered_wind (b : ordered p.length) (z : Torus.Wind (Fin p.length)) :
    Commute (((braid p).comp (orderedIn p)) b) (wind p z) :=
  wind_commute_pure p (orderedIn p b) (ordered_positions b.property) z

/-- The motions of the framed marks in the disk as framed loops. -/
def motionLift : Motion p.length →* FramedLifts.Γ p :=
  ((braid p).comp (orderedIn p)).noncommCoprod (wind p) (ordered_wind p)

theorem motionLift_mk (b : ordered p.length) (z : Torus.Wind (Fin p.length)) :
    motionLift p (b,z) = braid p (orderedIn p b) * wind p z := rfl

theorem motionLift_turning {x : Motion p.length} (hx : x ∈ turning p.length) :
    motionLift p x ∈ allTurns p := by
  rcases hx with ⟨b,⟨g,l,t,h,e⟩,rfl⟩|⟨i,rfl⟩
  · rw [motionLift_mk,map_one,mul_one]
    refine Or.inl ⟨orderedIn p b,⟨g⁻¹,l,t,h,?_⟩,rfl⟩
    change b.val = _
    rw [e,inv_inv]
  · rw [motionLift_mk,map_one,map_one,one_mul]
    exact Or.inr ⟨i,rfl⟩

variable (r : ℕ) [NeZero r] {G : Type*} [Group G] (f : FramedLifts.Γ p →* G)

/-- The disk group maps to every quotient of the framed group in which
the powers of the twists are killed. -/
def diskRoot : Twisted p.length r →* G ⧸ relations p r f :=
  Twisted.lift ((toRoot p r f).comp (motionLift p)) fun x hx => by
    rw [← map_pow]
    change toRoot p r f (motionLift p (x ^ r)) = 1
    rw [map_pow]
    exact MonoidHom.mem_ker.mp (all_power p r f
      (OrderedPowers.relation _ r (motionLift_turning p hx)))

theorem diskRoot_mk (x : Motion p.length) :
    diskRoot p r f (QuotientGroup.mk' _ x) = toRoot p r f (motionLift p x) := rfl

end Disk

section Sphere
variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
  (r : ℕ) [NeZero r]

/-- The disk group maps to the group of the sphere with the same marks. -/
abbrev diskSphere : Twisted p.length r →*
    FundamentalGroup (SphereSpace p h) (sphereBase p h y) ⧸ relations p r (framedSpherePush p h y) :=
  diskRoot p r (framedSpherePush p h y)

theorem sphere_kill {x : Motion p.length} (hx : framedSpherePush p h y (motionLift p x) = 1) :
    diskSphere p h y r (QuotientGroup.mk' _ x) = 1 := by
  rw [diskRoot_mk]
  change collapse p r _ (framedSpherePush p h y (motionLift p x)) = 1
  rw [hx,map_one]

theorem geo_empty (n a : ℕ) : geo r n a a = 1 := by
  have e : geoMotion n a a = 1 := by
    apply Prod.ext
    · apply Subtype.ext
      change twist n a (a-a) = 1
      rw [Nat.sub_self]
      rfl
    · funext j
      exact ite_eq_right (by omega)
  rw [geo,e,map_one]

/-- §4.1. If the loops of the single marks around all the others become
trivial, complementary disks have the same twist. -/
theorem complement_of_poles {n : ℕ} {G : Type*} [Group G] (φ : Twisted n r →* G)
    (full : φ (geo r n 0 n) = 1)
    (pole : ∀ k (hk : k < n), φ (QuotientGroup.mk' _ (poleMotion n k hk)) = 1)
    (k : ℕ) (hk : k ≤ n) : φ (geo r n 0 k) = φ (geo r n k n) := by
  induction hk using Nat.decreasingInduction with
  | self => rw [geo_empty,map_one]; exact full
  | of_succ k hk ih =>
    have e := congrArg φ (pole_form (r := r) k (show k < n from hk))
    rw [pole k hk,map_mul,map_mul,map_mul,map_inv,map_inv,ih] at e
    have c : Commute (φ (geo r n (k+1) n)) (φ (geo r n 0 k))⁻¹ :=
      ((geo_commute (Nat.zero_le _) (by omega) (Or.inr (by omega))).map φ).symm.inv_right
    have d : Commute (φ (geo r n k n)) (φ (geo r n (k+1) n))⁻¹ :=
      ((geo_commute (by omega) le_rfl (Or.inl ⟨by omega,le_rfl⟩)).map φ).inv_right
    rw [d.eq,c.eq,mul_assoc,mul_inv_cancel_left,inv_mul_eq_one] at e
    exact e

/-- The loop of one mark around all the others is trivial on the sphere,
once its frame is turned back twice. The path may pass the other marks
on either side. -/
theorem pole_kill (k : Fin p.length) (a : Disk p.length)
    (ak : positions p.length a ⟨p.length-1,by omega⟩ = k) (x : Motion p.length)
    (hx : x.1.val = twist p.length 0 p.length * (a * twist p.length 0 (p.length-1) * a⁻¹)⁻¹)
    (hz : ∀ j, (x.2 j).toAdd = if j = k then -2 else 0) :
    framedSpherePush p h y (motionLift p x) = 1 := by
  obtain ⟨b,z,g,kill,gk,bv,zv⟩ := pole_relation_all_marks p h y k
  obtain ⟨c,pc,rel⟩ := prefix_conjugate_pure p (by omega) a g (ak.trans gk.symm)
  have full := LeanK6.PeriodMaps.Puncture.Forget.full_central (m := p.length)
  have hz : x.2 = z := by
    funext j
    exact Multiplicative.toAdd.injective ((hz j).trans (zv j).symm)
  have hb : orderedIn p x.1 = c * b * c⁻¹ := by
    apply Subtype.ext
    change x.1.val = c.val * b.val * c.val⁻¹
    rw [hx,rel,bv]
    have f₂ := full (c.val * (g * twist p.length 0 (p.length-1) * g⁻¹) * c.val⁻¹)⁻¹
    rw [f₂.eq]
    have f₃ : c.val * (g * (twist p.length 0 (p.length-1))⁻¹ * g⁻¹ * twist p.length 0 p.length) *
        c.val⁻¹ = c.val * (g * (twist p.length 0 (p.length-1))⁻¹ * g⁻¹) * c.val⁻¹ *
          twist p.length 0 p.length := by
      have f₄ := full c.val⁻¹
      simp only [mul_assoc]
      rw [f₄.eq]
    rw [f₃]
    group
  have cw : Commute (braid p c) (wind p z) := wind_commute_pure p c pc z
  have e : motionLift p x = braid p c * (braid p b * wind p z) * (braid p c)⁻¹ := by
    rw [show x = (x.1,x.2) from rfl,motionLift_mk,hz,hb,map_mul,map_mul,map_inv]
    simp only [mul_assoc]
    rw [cw.inv_left.eq]
  rw [e,map_mul,map_mul,kill,mul_one,map_inv,mul_inv_cancel]

/-- A full turn of all the marks is trivial on the sphere, for every
labelling of the marks. -/
theorem sphere_full (c : Disk p.length) :
    diskSphere p h y r (conjDisk r c (geo r p.length 0 p.length)) = 1 := by
  have e := full_braid_eq_wind p h y
  have s : span p.length 0 p.length = (fullWind p)⁻¹ := by
    funext j
    exact ite_eq_left ⟨Nat.zero_le _,j.isLt⟩
  rw [geo,conjDisk_mk]
  apply sphere_kill
  have m : conjMotion c (geoMotion p.length 0 p.length) =
      (⟨twist p.length 0 p.length,twist_pure _ _ _⟩,(fullWind p)⁻¹) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change c * twist p.length 0 (p.length-0) * c⁻¹ = twist p.length 0 p.length
      rw [Nat.sub_zero,← (LeanK6.PeriodMaps.Puncture.Forget.full_central c).eq,
        mul_inv_cancel_right]
    · change moveFrames c (span p.length 0 p.length) = _
      rw [s]; rfl
  have b : orderedIn p ⟨twist p.length 0 p.length,twist_pure _ _ _⟩ =
      LeanK6.ColoredSpheres.Braid.DiskBraids.full p := Subtype.ext rfl
  rw [m,motionLift_mk,b,map_mul,map_inv,map_inv,e,mul_inv_cancel]

theorem sphere_pole (c : Disk p.length) (k : ℕ) (hk : k < p.length) :
    diskSphere p h y r (conjDisk r c (QuotientGroup.mk' _ (poleMotion p.length k hk))) = 1 := by
  rw [conjDisk_mk]
  apply sphere_kill
  obtain ⟨a,ak,ab⟩ := exists_pole p.length (p.length-k-1) k (by omega)
  refine pole_kill p h y (positions p.length c ⟨k,hk⟩) (c*a) ?_ _ ?_ ?_
  · rw [map_mul,Equiv.Perm.mul_apply,ak]
  · change c * ((over p.length 0 k * under p.length 0 k) *
      (under p.length k (p.length-k-1) * over p.length k (p.length-k-1))) * c⁻¹ = _
    rw [← ab]
    have f := LeanK6.PeriodMaps.Puncture.Forget.full_central (m := p.length) c
    calc
      _ = (c * twist p.length 0 p.length) * (a * twist p.length 0 (p.length-1) * a⁻¹)⁻¹ * c⁻¹ := by
        simp only [mul_assoc]
      _ = _ := by rw [← f.eq]; group
  · intro j
    change (if ((positions p.length c).symm j).val = k then Multiplicative.ofAdd (-2) else
      1 : Multiplicative ℤ).toAdd = _
    have e : ((positions p.length c).symm j).val = k ↔ j = positions p.length c ⟨k,hk⟩ := by
      rw [← Equiv.symm_apply_eq,Fin.ext_iff]
    by_cases q : j = positions p.length c ⟨k,hk⟩
    · rw [ite_eq_left (e.mpr q),ite_eq_left q]; rfl
    · rw [ite_eq_right (fun t => q (e.mp t)),ite_eq_right q]; rfl

/-- §4.1. Complementary disks on the sphere have the same twist, for
every labelling of the marks. -/
theorem sphere_complement (c : Disk p.length) (k : ℕ) (hk : k ≤ p.length) :
    diskSphere p h y r (conjDisk r c (geo r p.length 0 k)) =
      diskSphere p h y r (conjDisk r c (geo r p.length k p.length)) :=
  complement_of_poles r ((diskSphere p h y r).comp (conjDisk r c)) (sphere_full p h y r c)
    (sphere_pole p h y r c) k hk

end Sphere
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
