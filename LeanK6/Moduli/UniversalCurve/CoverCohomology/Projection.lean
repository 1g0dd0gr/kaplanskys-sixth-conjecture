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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Windows
public import LeanK6.Moduli.UniversalCurve.CoverCohomology.MeromorphicRatio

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

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]

variable (l : U →ₐ[R] W) (r : V →ₐ[R] W) (s : V →ₐ[R] R)

open Polynomial
open scoped TensorProduct

variable [Algebra R[X] U] [IsScalarTower R R[X] U] [Module.Finite R[X] U]

variable [Algebra R[X] V] [IsScalarTower R R[X] V]
  [Module.Projective R[X] U] [Module.Projective R[X] V]

include s in
theorem acyclic_of_projection
    (hinv : l (algebraMap R[X] U X) * r (algebraMap R[X] V X) = 1)
    (hL : let _ := l.toAlgebra
          IsLocalization.Away (algebraMap R[X] U X) W)
    (hR : let _ := r.toAlgebra
          IsLocalization.Away (algebraMap R[X] V X) W)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
      Acyclic (Algebra.TensorProduct.map (AlgHom.id K K) l)
        (Algebra.TensorProduct.map (AlgHom.id K K) r)) : Acyclic l r := by
  let : Algebra U W := l.toAlgebra
  let : Algebra V W := r.toAlgebra
  have : IsScalarTower R U W := IsScalarTower.of_algebraMap_eq fun a => (l.commutes a).symm
  have : IsLocalization.Away (algebraMap R[X] U X) W := hL
  have : IsLocalization.Away (algebraMap R[X] V X) W := hR
  have := Module.Projective.trans R R[X] U
  have := Module.Projective.trans R R[X] V
  have := overlap_projective R U W
  exact acyclic_of_windows l r s _ hinv
    (IsLocalization.Away.surj (algebraMap R[X] U X))
    (fun u => IsLocalization.Away.surj (algebraMap R[X] V X) (l u)) h

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
