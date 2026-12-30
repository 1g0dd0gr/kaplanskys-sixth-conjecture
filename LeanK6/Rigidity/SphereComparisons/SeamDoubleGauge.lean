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

public import LeanK6.Rigidity.SphereComparisons.SeamDoublePower
public import LeanK6.Rigidity.Cohomology.Sphere.Gauge

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5200

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral DiskBraids

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J)))

local notation "C" => diagonal e
local notation "B" => Crossing.doubled T hs

theorem seam_double_full (p : List (Fin n)) : artinOf C B p (DiskBraids.full p) = 1 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (artinOf C B p (DiskBraids.full p) z).val = z.val
  rw [(tracks_whole C B p).artin (g:=DiskBraids.full p),double_whole,inv_apply,
    twist_counit B (Crossing.prod_involutive hs),one_smul]

theorem seam_diagonal_twist (i : Fin n) : (C i).act (B).twist = 1 := by
  have h := congrArg (C i).act ((B).curl_twist (Crossing.prod_involutive hs))
  rwa [map_mul,diagonal_curl,one_mul,map_one] at h

variable [CharZero k] [∀ i, NeZero (d i)]

theorem seam_double_omitted (i : Fin n) (p : List (Fin n))
    (z : invSpace (doubleWord e (i::p)).act) :
    inside C i (whole C B p) z.val = z.val := by
  let X := (C i).X
  let Y := (doubleWord e p).X
  have f : (whole C B p).toLinearMap = (doubleWord e p).act (B).twist :=
    LinearMap.ext (double_whole e T hs p)
  change (whole C B p).toLinearMap.lTensor X z.val = _
  rw [f,← slide (C i).act (doubleWord e p).act (B).twist z.val z.property,
    Capsule.mirror (tensorOfSplit k d d e e) B (Crossing.prod_involutive hs),
    seam_diagonal_twist]
  change TensorProduct.map (1 : Module.End k X) (1 : Module.End k Y) z.val = _
  rw [TensorProduct.map_one]
  rfl

theorem seam_double_last (p : List (Fin n)) (g : Disk p.length) (hp : 0 < p.length) :
    artinOf C B p (basedTwist p g 1 (p.length-1)) = 1 := by
  have he := shuffle_length g p
  generalize hq : shuffle p.length g p = q at he
  cases q with
  | nil => simp at he; omega
  | cons i q =>
    obtain ⟨f,hf,_,_⟩ := track_exists C B g rfl hq
    exact (based_scalar C B hf (complement_tracks C B i q he)
      (a:=1) (fun z => (seam_double_omitted e T hs i q z).trans (one_smul k z.val).symm)).trans
      (one_smul k _)

theorem seam_double_prefix (p : List (Fin n)) (g : Disk p.length) (hp : 0 < p.length) :
    artinOf C B p (basedTwist p g⁻¹ 0 (p.length-1)) = 1 := by
  let s := DiskBraids.over p.length 0 (p.length-1)
  have ht : s⁻¹ * DiskBraids.twist p.length 0 (p.length-1) * s =
      DiskBraids.twist p.length 1 (p.length-1) :=
    LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Ordered.Cluster.right_twist (by omega) le_rfl
  have b : basedTwist p (g*s)⁻¹ 1 (p.length-1) =
      basedTwist p g⁻¹ 0 (p.length-1) := by
    apply Subtype.ext
    simp only [basedTwist,inv_inv,← ht,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  rw [← b]
  exact seam_double_last e T hs p _ hp

end LeanK6.ColoredSpheres.Braid.RibbonOperators

end
