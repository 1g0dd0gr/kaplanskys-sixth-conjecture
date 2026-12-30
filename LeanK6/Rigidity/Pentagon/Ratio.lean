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

public import LeanK6.Rigidity.Pentagon.Interpolation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

def fraction (x : Config m) (p : Triple m) : ℝ :=
  (x.val p.val.2.1 - x.val p.val.1) / (x.val p.val.2.2 - x.val p.val.1)

theorem denominator (x : Config m) (p : Triple m) : 0 < x.val p.val.2.2 - x.val p.val.1 :=
  sub_pos.mpr (x.property (p.property.1.trans p.property.2))

theorem range_fraction (x : Config m) (p : Triple m) : fraction x p ∈ I :=
  ⟨(div_pos (sub_pos.mpr (x.property p.property.1)) (denominator x p)).le,
    (div_lt_one (denominator x p)).mpr (sub_lt_sub_right (x.property p.property.2) _)|>.le⟩

variable {p : Triple m} {x y : Config m} {s c : ℝ}

theorem fraction_lower (hx : c ≤ fraction x p) (hy : c ≤ fraction y p)
    (hs : 0 ≤ s) (ht : s < 1) : c ≤ fraction (interpolate x y s hs ht) p := by
  have u := mul_le_mul_of_nonneg_left ((le_div_iff₀ (denominator x p)).mp hx) (sub_pos.mpr ht).le
  have v := mul_le_mul_of_nonneg_left ((le_div_iff₀ (denominator y p)).mp hy) hs
  apply (le_div_iff₀ (denominator _ p)).mpr
  dsimp only [interpolate,affine]
  convert! add_le_add u v using 1 <;> ring

theorem fraction_upper (hx : fraction x p ≤ c) (hy : fraction y p ≤ c)
    (hs : 0 ≤ s) (ht : s < 1) : fraction (interpolate x y s hs ht) p ≤ c := by
  have u := mul_le_mul_of_nonneg_left ((div_le_iff₀ (denominator x p)).mp hx) (sub_pos.mpr ht).le
  have v := mul_le_mul_of_nonneg_left ((div_le_iff₀ (denominator y p)).mp hy) hs
  apply (div_le_iff₀ (denominator _ p)).mpr
  dsimp only [interpolate,affine]
  convert! add_le_add u v using 1 <;> ring

theorem fraction_limit (f : ℤ → Config m)
    (h : Tendsto (fun j => fraction (f j) p) atTop (𝓝 c)) :
    Tendsto (fun s => fraction (linear f s) p) atTop (𝓝 c) := by
  have a : Tendsto (fun s : ℝ => fraction (f ⌊s⌋) p) atTop (𝓝 c) :=
    h.comp tendsto_floor_atTop
  have b : Tendsto (fun s : ℝ => fraction (f (⌊s⌋+1)) p) atTop (𝓝 c) :=
    h.comp (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by decide : (0:ℤ) ≤ 1))
      tendsto_floor_atTop)
  have low := a.min b
  have high := a.max b
  rw [min_self] at low
  rw [max_self] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low high (fun s => ?_) (fun s => ?_)
  · exact fraction_lower (min_le_left _ _) (min_le_right _ _) _ _
  · exact fraction_upper (le_max_left _ _) (le_max_right _ _) _ _

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
