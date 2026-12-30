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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Assembly
public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Projection
public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverCover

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

def RationalTreeCover {K : Type} [Field K] {A B D : Type}
    [CommRing A] [CommRing B] [CommRing D] [Algebra K A] [Algebra K B] [Algebra K D]
    (j : A →ₐ[K] D) (k : B →ₐ[K] D) : Prop :=
  TwoOpens.Assembled (fun C => LineCover C.l C.r) (TwoOpens.ofMaps j k)

def ProjectiveChart (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A]
    (x : A) : Prop :=
  let _ := (aeval (R := R) x).toAlgebra
  Module.Finite R[X] A ∧ Module.Projective R[X] A

def TreeProjection (l : U →ₐ[R] W) (r : V →ₐ[R] W) : Prop :=
  (∃ (x : U) (y : V), l x * r y = 1 ∧ ProjectiveChart R x ∧ ProjectiveChart R y ∧
    (let _ := l.toAlgebra; IsLocalization.Away x W) ∧
    (let _ := r.toAlgebra; IsLocalization.Away y W)) ∧
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
    RationalTreeCover (Algebra.TensorProduct.map (AlgHom.id K K) l)
      (Algebra.TensorProduct.map (AlgHom.id K K) r)

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
