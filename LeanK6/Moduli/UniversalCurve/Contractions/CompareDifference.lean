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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Difference
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

open scoped TensorProduct
variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
    [Algebra R U] [Algebra R V] [Algebra R W]
variable (l : U →ₐ[R] W) (r : V →ₐ[R] W) (s : V →ₐ[R] R)
variable (K : Type) [CommRing K] [Algebra R K]

def tensorSection : K ⊗[R] V →ₐ[K] K :=
  (Algebra.TensorProduct.rid R K K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K K) s)

def tensorOutput (R W K : Type) [CommRing R] [CommRing W] [CommRing K]
    [Algebra R W] [Algebra R K] : K ⊗[R] (W × R) ≃ₗ[K] (K ⊗[R] W) × K :=
  (TensorProduct.prodRight R K K W R).trans (LinearEquiv.prodCongr (LinearEquiv.refl K _)
    (Algebra.TensorProduct.rid R K K).toLinearEquiv)

theorem difference_tensor (z : K ⊗[R] (U × V)) :
    tensorOutput R W K ((difference l r s).lTensor K z) =
    difference (Algebra.TensorProduct.map (AlgHom.id K K) l)
      (Algebra.TensorProduct.map (AlgHom.id K K) r) (tensorSection s K)
      (TensorProduct.prodRight R K K U V z) := by
  induction z with
  | tmul k x =>
    change (k ⊗ₜ[R] (r x.2 - l x.1), s x.2 • k) =
      (k ⊗ₜ[R] r x.2 - k ⊗ₜ[R] l x.1, s x.2 • k)
    rw [TensorProduct.tmul_sub]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem difference_bijective_of_fiber
    (h : Acyclic (Algebra.TensorProduct.map (AlgHom.id K K) l)
      (Algebra.TensorProduct.map (AlgHom.id K K) r)) :
    Function.Bijective ((difference l r s).lTensor K) := by
  let G := difference (Algebra.TensorProduct.map (AlgHom.id K K) l)
    (Algebra.TensorProduct.map (AlgHom.id K K) r) (tensorSection s K)
  let d := TensorProduct.prodRight R K K U V
  let c := tensorOutput R W K
  have b : Function.Bijective G := difference_bijective_of_acyclic _ _ _ h
  have e : ⇑((difference l r s).lTensor K) = c.symm ∘ G ∘ d := by
    funext z
    exact (c.eq_symm_apply).mpr (difference_tensor l r s K z)
  rw [e]
  exact c.symm.bijective.comp (b.comp d.bijective)

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
