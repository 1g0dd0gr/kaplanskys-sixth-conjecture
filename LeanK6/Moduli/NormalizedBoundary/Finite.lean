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

public import LeanK6.Moduli.NormalizedBoundary.Chart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 75000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra
open Moduli Normalization
open scoped Classical

theorem Normalization.Pieces.diagonal_finite {R ι : Type} [CommRing R] [Finite ι]
    (I : ι → Ideal R) : (Pieces.diagonal I).Finite := by
  have k : Pieces.diagonal I = algebraMap R (Pieces I) := RingHom.ext fun _ => rfl
  rw [k,RingHom.finite_algebraMap]
  infer_instance

theorem Slice.normalization_finite {m : ℕ} (T : Tree m) (r : ℕ) :
    (Normalization.restrict (Slice.seamIdeal T r)).Finite := by
  let I := Slice.seamIdeal T r
  let q := Slice.normalization T r
  have k : q.symm.toRingHom.comp (Pieces.diagonal I) = Normalization.restrict I := by
    apply RingHom.ext
    intro a
    exact q.symm_apply_eq.mpr (Slice.normalization_apply T r a).symm
  exact k ▸ (RingHom.Finite.of_surjective _ q.symm.surjective).comp (Pieces.diagonal_finite I)

end LeanK6.Divisibility.RootAlgebra
end
