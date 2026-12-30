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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Tree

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

open Polynomial
open scoped TensorProduct

variable {l : U →ₐ[R] W} {r : V →ₐ[R] W}

theorem acyclic_of_coordinate_pair (s : V →ₐ[R] R)
    (x : U) (y : V) (e : l x * r y = 1)
    (hu : ProjectiveChart R x) (hv : ProjectiveChart R y)
    (hl : let _ := l.toAlgebra; IsLocalization.Away x W)
    (hr : let _ := r.toAlgebra; IsLocalization.Away y W)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
      Acyclic (Algebra.TensorProduct.map (AlgHom.id K K) l)
        (Algebra.TensorProduct.map (AlgHom.id K K) r)) : Acyclic l r := by
  let : Algebra R[X] U := (aeval (R := R) x).toAlgebra
  let : Algebra R[X] V := (aeval (R := R) y).toAlgebra
  have : IsScalarTower R R[X] U :=
    IsScalarTower.of_algebraMap_eq fun a => ((aeval (R := R) x).commutes a).symm
  have : IsScalarTower R R[X] V :=
    IsScalarTower.of_algebraMap_eq fun a => ((aeval (R := R) y).commutes a).symm
  have : Module.Finite R[X] U := hu.1
  have : Module.Projective R[X] U := hu.2
  have : Module.Projective R[X] V := hv.2
  have ex : algebraMap R[X] U X = x := aeval_X x
  have ey : algebraMap R[X] V X = y := aeval_X y
  refine acyclic_of_projection l r s ?_ ?_ ?_ h
  · rwa [ex, ey]
  · rwa [ex]
  · rwa [ey]

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
