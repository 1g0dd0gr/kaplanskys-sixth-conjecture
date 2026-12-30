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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoPermutation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Every connected component of every sheet intersection meets the
distinct-abscissa locus. Factor its bridge there, without deforming an
arbitrary path into general position. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
open Filter Atlas
namespace Sheet
variable {c d e : Sheet m} {x y z : Conf m} {u v : Points m}


def spread (x : Conf m) : Conf m :=
  ⟨fun i => ⟨(((rank x).symm i).val:ℝ),(x.val i).im⟩,fun _ _ h =>
    (rank x).symm.injective (Fin.ext (Nat.cast_injective (R:=ℝ) (congrArg Complex.re h)))⟩

theorem spread_permute (x : Conf m) (g : Perm m) :
    spread (permute g x) = permute g (spread x) := by
  refine Subtype.ext (funext (fun i => Complex.ext ?_ rfl))
  change (((rank (permute g x)).symm i).val:ℝ) = ((rank x).symm (g i)).val
  rw [rank_permute]
  rfl

theorem spread_mem (hx : x ∈ area c) : spread x ∈ area c := by
  refine of_order ?_ (fun _ _ h he => im (x:=x) hx h he)
  intro i j hij
  exact Nat.cast_lt.mpr ((rank_lt x i j).mpr (.inl (re hx hij)))

theorem spread_sorted (x : Conf m) :
    permute (rank x) (spread x) ∈ area (horizontal m) :=
  horizontal_iff.mpr ((horizontal_iff (x:=permute (rank x) (diagram (rank x)))).mp (across (rank x)))

theorem motion_spread (hx : x ∈ area c) :
    bridge (down (spread_mem hx)) (down' (rank x) (spread_sorted x)) = motion (rank x) :=
  motion_eq (spread_mem hx) (rank x) (spread_sorted x)

theorem resolve (hx : x ∈ area c) (g : Perm m) (hy : permute g x ∈ area d) :
    bridge (down hx) (down' g hy) =
    motion (rank x) * (motion (rank (permute g x)))⁻¹ := by
  have hz : permute g (spread x) ∈ area d := by rw [← spread_permute];exact spread_mem hy
  rw [shift hx (spread_mem hx) g hy hz]
  apply eq_mul_inv_iff_mul_eq.mpr
  rw [← motion_spread hy,← motion_spread hx]
  have e : q (spread (permute g x)) = q (spread x) := by
    rw [spread_permute,q_permute]
  rw [relocate (down (spread_mem hy)) (down' (rank (permute g x)) (spread_sorted _))
    (down' g hz) (down' _ (spread_sorted x)) e,bridge_mul]

theorem generate (H : Subgroup (Ordinary m)) (h : ∀ g, motion g ∈ H) : H = ⊤ := by
  apply all
  intro c d u hc hd
  obtain ⟨x,hx,rfl⟩ := hc
  obtain ⟨y,hy,he⟩ := hd
  obtain ⟨g,eq⟩ := ((full m).orbit _ _).mp he.symm
  change permute g x = y at eq
  subst y
  rw [resolve hx g hy]
  exact H.mul_mem (h _) (H.inv_mem (h _))

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
