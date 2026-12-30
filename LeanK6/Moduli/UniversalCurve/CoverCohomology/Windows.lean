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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Cokernel
public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Finite
public import LeanK6.Moduli.UniversalCurve.Contractions.CompareProjective
public import LeanK6.Moduli.UniversalCurve.Contractions.CompareDifference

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

include s in
theorem acyclic_of_windows [Module.Projective R U] [Module.Projective R V]
    [Module.Projective R W] (t : V) (hinv : l (algebraMap R[X] U X) * r t = 1)
    (hL : ∀ w, ∃ (n : ℕ) (u : U), w * l (algebraMap R[X] U X) ^ n = l u)
    (hR : ∀ u, ∃ (m : ℕ) (v : V), l u * r t ^ m = r v)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
      Acyclic (Algebra.TensorProduct.map (AlgHom.id K K) l)
        (Algebra.TensorProduct.map (AlgHom.id K K) r)) : Acyclic l r := by
  have : Module.Finite R ((W × R) ⧸ LinearMap.range (difference l r s)) :=
    finite_of_windows l (residue l r s) r t hinv (residue_left l r s)
      (residue_right l r s) hL hR (residue_surjective l r s)
  exact acyclic_of_difference l r s <|
    bijective_of_geometric _ fun K _ _ _ => difference_bijective_of_fiber l r s K (h K)

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
