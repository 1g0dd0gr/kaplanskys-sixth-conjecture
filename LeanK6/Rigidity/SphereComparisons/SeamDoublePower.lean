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

public import LeanK6.ColoredSpheres.RibbonOperators.FuseTurn
public import LeanK6.ColoredSpheres.RibbonOperators.Torsion
public import LeanK6.Divisibility.TensorProducts.SplitTensor
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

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

variable {r : ℕ}

private theorem seam_antipode_power (x : J) (a : ℕ) :
    antipode k (x ^ a) = antipode k x ^ a := by
  induction a with
  | zero => rw [pow_zero,pow_zero,HopfAlgebra.antipode_one]
  | succ a ih => rw [pow_succ,LeanK6.RegularTrace.antipode_product k,ih,pow_succ']

include hs in
theorem seam_twist_power (hr : T.curl ^ r = 1) : T.twist ^ r = 1 := by
  have h := (T.curl_commute hs T.twist).mul_pow r
  rwa [T.curl_twist hs,one_pow,hr,one_mul,eq_comm] at h

theorem seam_reverse_curl_power (hr : T.curl ^ r = 1) : (T.reverse hs).curl ^ r = 1 := by
  apply hs.injective
  rw [seam_antipode_power,T.antipode_reverse_curl hs,HopfAlgebra.antipode_one]
  exact seam_twist_power T hs hr

theorem seam_double_curl_power (hr : T.curl ^ r = 1) : (T.doubled hs).curl ^ r = 1 := by
  rw [Crossing.doubled,Crossing.product_curl,Algebra.TensorProduct.tmul_pow,hr,
    seam_reverse_curl_power T hs hr]
  rfl

open LeanK6.PeriodMaps

theorem seam_double_artin
    (hr : T.curl ^ r = 1)
    (p : List (Fin n)) (g : colored p) (hg : g ∈ turns p) :
    (artinOf (diagonal e) (T.doubled hs) p g) ^ r = 1 :=
  artinOf_pow_of_split (diagonal e) (T.doubled hs) (tensorOfSplit k d d e e)
    (Crossing.prod_involutive hs) (seam_double_curl_power T hs hr) p g hg

theorem seam_double_disk_kernel
    (hr : T.curl ^ r = 1)
    (p : List (Fin n)) :
    OrderedPowers.colored (turns p) r ≤ (artinOf (diagonal e) (T.doubled hs) p).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g,hg,rfl⟩
  exact MonoidHom.mem_ker.mpr ((map_pow _ g r).trans (seam_double_artin e T hs hr p g hg))

end LeanK6.ColoredSpheres.Braid.RibbonOperators

end
