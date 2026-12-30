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

public import LeanK6.Rigidity.SphereComparisons.SpherePadding
public import LeanK6.Rigidity.SphereComparisons.CohomologyOnSchemes
public import LeanK6.Rigidity.SphereComparisons.OrdinaryChange
public import LeanK6.ColoredSpheres.TensorActions.Blocks
public import LeanK6.TensorNorms.TensorWords.StructuralMorphisms
public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.Algebra.FieldTransport
public import LeanK6.Algebra.Double.Split
public import LeanK6.LinkInvariants.RibbonStructure

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Statements
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace
open BuildDouble BuildDouble.OrdinaryChange
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common FourFaces LeanK6.AllWords

local notation "Q̄" => AlgebraicClosure ℚ

/-- The choices used below exist for every semisimple Hopf algebra. -/
theorem exists_center (H : Type) [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H]
    [IsSemisimpleRing H] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (_ : ∀ i, NeZero (d i)) (a : Basis (BlockIx d) Q̄ H)
      (_ : Fits a (matrixTable d)) (m : ℕ) (c : Fin m → ℕ) (_ : ∀ i, NeZero (c i)),
      Nonempty (Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) := by
  obtain ⟨n, d, hd, ⟨u⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed Q̄ H
  obtain ⟨m, c, hc, e, -, -⟩ := Block.split.{0} (splitBasis u) (split_fits u)
    (antipode_involutive (K := Q̄) (H := H))
  exact ⟨n, d, hd, splitBasis u, split_fits u, m, c, hc, ⟨e⟩⟩

variable {H : Type} [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
  {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
  (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) (f : Q̄ →+* ℂ)

omit [FiniteDimensional Q̄ H] [IsSemisimpleRing H] [∀ i, NeZero (d i)] [∀ i, NeZero (c i)] in
include ha e in
theorem colors_nonempty : Nonempty (Fin m) := by
  by_contra hn
  have h := (Ribbon.double_dimension a ha).symm.trans (finrank_split e)
  have he : ∑ i, (c i)^2 = 0 := Finset.sum_eq_zero fun i _ => (hn ⟨i⟩).elim
  exact (pow_ne_zero _ (Ribbon.dimension_ne_zero a)) (h.trans he)

end LeanK6.Statements
end
