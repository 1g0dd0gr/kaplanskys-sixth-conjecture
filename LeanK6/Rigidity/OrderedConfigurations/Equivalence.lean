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

public import LeanK6.Rigidity.OrderedConfigurations.Gauge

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

open LeanK6.PeriodMaps.Sphere

theorem discard_band (r n : ℕ) :
    (discard r n).comp (band r (last_cuts _ _ (Nat.sub_le n 1))) =
      MonoidHom.id (Twisted (n-1) r) := by
  apply hom_ext
  intro a b hab hb
  rw [MonoidHom.comp_apply,band_geo _ hab hb,MonoidHom.id_apply]
  cases n with
  | zero => omega
  | succ n => exact project_geo hab hb

variable (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (r : ℕ) [NeZero r] (c : Disk p.length)

local notation "G" => orderedRoot p h y r

def allMarks : Twisted p.length r →* G :=
  (diskSphere p h y r).codRestrict _ (fun x => by rw [← disk_ordered]; exact ⟨x,rfl⟩)

theorem allMarks_onto : Function.Surjective (allMarks p h y r) := by
  rintro ⟨x,hx⟩
  rw [← disk_ordered] at hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a,rfl⟩

def readLast : G →* Twisted (p.length-1) r :=
  MonoidHom.liftOfSurjective (allMarks p h y r) (allMarks_onto p h y r)
    ⟨(discard r p.length).comp (conjDisk r c⁻¹),fun _ hx =>
      discard_kernel p h y r (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)) _⟩

theorem readLast_allMarks (x : Twisted p.length r) :
    readLast p h y r c (allMarks p h y r x) = discard r p.length (conjDisk r c⁻¹ x) := by
  unfold readLast
  rw [MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply]
  rfl

def includeLast : Twisted (p.length-1) r →* G :=
  (marking p h y r c).codRestrict _ (fun x => by rw [← marking_range p h y r c]; exact ⟨x,rfl⟩)

theorem includeLast_onto : Function.Surjective (includeLast p h y r c) := by
  rintro ⟨x,hx⟩
  rw [← marking_range p h y r c] at hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a,rfl⟩

theorem readLast_includeLast (x : Twisted (p.length-1) r) :
    readLast p h y r c (includeLast p h y r c x) = x := by
  let z := band r (last_cuts _ _ (Nat.sub_le p.length 1)) x
  change readLast p h y r c (allMarks p h y r (conjDisk r c z)) = _
  rw [readLast_allMarks,← MonoidHom.comp_apply (conjDisk r c⁻¹),← conjDisk_mul,inv_mul_cancel,conjDisk_one,
    MonoidHom.id_apply]
  exact DFunLike.congr_fun (discard_band r p.length) x

def markingEquiv : Twisted (p.length-1) r ≃* G where
  toFun := includeLast p h y r c
  invFun := readLast p h y r c
  left_inv := readLast_includeLast p h y r c
  right_inv z := by
    obtain ⟨x,rfl⟩ := includeLast_onto p h y r c z
    rw [readLast_includeLast]
  map_mul' := map_mul _

theorem markingEquiv_apply (x : Twisted (p.length-1) r) :
    (markingEquiv p h y r c x).val = marking p h y r c x := rfl

theorem markingEquiv_symm (x : Twisted p.length r) :
    (markingEquiv p h y r c).symm (allMarks p h y r x) =
      discard r p.length (conjDisk r c⁻¹ x) :=
  readLast_allMarks p h y r c x

theorem marking_injective : Function.Injective (marking p h y r c) :=
  fun _ _ e => (markingEquiv p h y r c).injective (Subtype.ext e)

end LeanK6.Divisibility.Ordered
end

