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

public import LeanK6.LinkInvariants.ObjectColors.Intertwining

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ObjectColors
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon LeanK6.Statements LeanK6.Statements.Links
open SphericalLinks Colors Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 200000
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {A : Type} {N M : A → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K d} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    {Q : ∀ i, J →ₐ[K] Matrix (Fin (M i)) (Fin (M i)) K}


def ofModule (K J : Type) [Field K] [Ring J] [HopfAlgebra K J]
    (V : Type) [AddCommGroup V] [Module K V] [Module J V] [IsScalarTower K J V]
    [FiniteDimensional K V] : Label K J where
  X := V
  act := Algebra.lsmul K K V

structure Isomorphism (U V : Label K J) where
  e : U.X ≃ₗ[K] V.X
  linear : ∀ g x, V.act g (e x) = e (U.act g x)

def identity (U : Label K J) : Isomorphism U U := ⟨LinearEquiv.refl _ _,fun _ _ => rfl⟩

def matrix {l : ℕ} (U : Label K J) (b : Basis (Fin l) K U.X) :
    J →ₐ[K] Matrix (Fin l) (Fin l) K :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp U.act

def intertwiner {l m : ℕ} {U V : Label K J}
    (b : Basis (Fin l) K U.X) (c : Basis (Fin m) K V.X) (u : Isomorphism U V) :
    Change (matrix U b) (matrix V c) where
  toQ := LinearMap.toMatrix b c u.e.toLinearMap
  toP := LinearMap.toMatrix c b u.e.symm.toLinearMap
  left := by rw [← LinearMap.toMatrix_comp,u.e.symm_comp,LinearMap.toMatrix_id]
  right := by rw [← LinearMap.toMatrix_comp,u.e.comp_symm,LinearMap.toMatrix_id]
  intertwines g := by
    change LinearMap.toMatrix c c (V.act g) * LinearMap.toMatrix b c u.e.toLinearMap =
      LinearMap.toMatrix b c u.e.toLinearMap * LinearMap.toMatrix b b (U.act g)
    rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
    exact congrArg (LinearMap.toMatrix b c) (LinearMap.ext (u.linear g))

structure Coordinates (U : A → Label K J) where
  dim : A → ℕ
  basis : ∀ i, Basis (Fin (dim i)) K (U i).X

def standard (U : A → Label K J) : Coordinates U where
  dim i := finrank K (U i).X
  basis i := finBasis K (U i).X

def Coordinates.coefficients {U : A → Label K J} (b : Coordinates U) (i : A) :=
  matrix (U i) (b.basis i)

variable (P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K)

def objects (i : A) : Label K J where
  X := Fin (N i) → K
  act := (Matrix.toLinAlgEquiv (Pi.basisFun K (Fin (N i)))).toAlgHom.comp (P i)

def given : Coordinates (objects P) where
  dim := N
  basis i := Pi.basisFun K (Fin (N i))

theorem coefficients_given : (given P).coefficients = P := by
  funext i
  exact AlgHom.ext (fun g => LinearMap.toMatrixAlgEquiv_toLinAlgEquiv
    (Pi.basisFun K (Fin (N i))) (P i g))

end LeanK6.Divisibility.ObjectColors
end

