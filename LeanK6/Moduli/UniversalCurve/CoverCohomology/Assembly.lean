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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Seam

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

variable {K : Type} [CommRing K]

namespace TwoOpens

inductive Assembled (component : TwoOpens K → Prop) : TwoOpens K → Prop
  | single {A} (h : component A) : Assembled component A
  | exch {A} (h : Assembled component (swap A)) : Assembled component A
  | join {A B C} {i : Face A B} {j : Face A C} (n : Seam i j)
      (hb : Assembled component B) (hc : Assembled component C) : Assembled component A

theorem Assembled.acyclic {component : TwoOpens K → Prop}
    (h : ∀ A, component A → Acyclic A.l A.r) {A : TwoOpens K}
    (ha : Assembled component A) : Acyclic A.l A.r := by
  induction ha with
  | single ha => exact h _ ha
  | exch _ ih => exact swap_acyclic ih
  | join n _ _ hb hc => exact n.paste hb hc

end TwoOpens

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
