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

public import LeanK6.ColoredSpheres.RibbonOperators.SeamLeading
public import LeanK6.ColoredSpheres.RibbonOperators.SeamInvariant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5800

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral DiskBraids
open Module Coalgebra HopfAlgebra TensorProduct
open scoped Classical

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} (C : I → Label k J) (T : Crossing k J)

variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
variable (hs : Function.Involutive (antipode k (A:=J))) {r : ℕ}

include e hs in
theorem colored_leading_power (hr : T.curl ^ r = 1) (p q : List I) :
    (artinOf C T (p++q) (cut (p++q) 0 p.length))^r = 1 := by
  have hf : ∀ i, ((C i).act T.curl)^r = 1 :=
    fun i => SeamSimple.curl_pow e T hs (fun j => by rw [← map_pow,hr,map_one]) (C i)
  exact leading_of_seam C T hs hf p q
    (SeamSimple.cut_twist_pow_val e T hs hr (wordOf C p) (wordOf C q))

include e hs in
theorem artinOf_pow_of_split (hr : T.curl ^ r = 1) (p : List I) (g : colored p)
    (hg : g ∈ turns p) : (artinOf C T p g)^r = 1 :=
  artinOf_pow_of_leading C T (colored_leading_power C T e hs hr) p g hg

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
