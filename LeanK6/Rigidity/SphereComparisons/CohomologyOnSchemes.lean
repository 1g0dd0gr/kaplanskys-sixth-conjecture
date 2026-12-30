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

public import LeanK6.Rigidity.SphereComparisons.Scheme
public import LeanK6.Rigidity.Cohomology.Analytic.Resolved

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

/-! The integrality criterion on analytic points of the resolved scheme.

Here the arithmetic input is uniform in the scheme and the complex
local system. All applications to the constituents of the coloured
sphere representations use the same input.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Algebraic
open LeanK6.IntegralTensors

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]

open LocalSystems.Common FourFaces

def OrderedBlocks {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J) : Prop :=
  ∃ c : ℕ, ∀ (p : List (Fin n)), 3 ≤ p.length → (∀ i, c ≤ tally p i) →
    OrderedSemisimple e T p

theorem ordered_scheme {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=J)))
    (ord : OrderedBlocks e T) (eg : BettiIntegrality) :
    HighScheme e T hs := by
  obtain ⟨c, high⟩ := ord
  exact ⟨c, fun p h count =>
    ⟨high p h count, scheme_topological e T hs p h 1 eg⟩⟩

open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.TraceBounds Module
open BuildDouble BuildDouble.OrdinaryChange
open scoped Classical

variable {A ι : Type} [Ring A] [HopfAlgebra (AlgebraicClosure ℚ) A]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (a : Basis ι (AlgebraicClosure ℚ) A) (ha : Fits a t)
  (sa : Function.Involutive (HopfAlgebra.antipode (AlgebraicClosure ℚ) (A:=A)))
  (e : Presented t (LeanK6.Power.Half.read a) ≃ₐ[AlgebraicClosure ℚ] SplitAlg (AlgebraicClosure ℚ) d)
  (f : AlgebraicClosure ℚ →+* ℂ)

def ComplexPeriods : Prop :=
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  letI := DoubleOperations.hopf b hb sb (splitBasis ec)
  let Tc := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  OrderedPeriodPrimitives ec Tc hs ∧ OrderedBlocks ec Tc

theorem topological_scheme
    (data : ComplexPeriods a ha sa e f) (eg : BettiIntegrality) :
    ComplexScheme a ha sa e f := by
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  letI := DoubleOperations.hopf b hb sb (splitBasis ec)
  let Tc := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  have h : OrderedPeriodPrimitives ec Tc hs ∧ OrderedBlocks ec Tc := data
  exact ⟨h.1, ordered_scheme ec Tc hs h.2 eg⟩

theorem topological_lattice [Nonempty (Fin n)]
    (data : ComplexPeriods a ha sa e f) (eg : BettiIntegrality) :
    ComplexLattice a ha sa e f :=
  scheme_lattice a ha sa e f (topological_scheme a ha sa e f data eg)

theorem topological_link [Nonempty (Fin n)]
    (data : ComplexPeriods a ha sa e f) (eg : BettiIntegrality)
    (p : ℕ) [Fact p.Prime] :
    letI : Algebra (AlgebraicClosure ℚ) (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha sa
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    ∀ (w : List (Fin n)) (β : (word ep w).X ≃ₗ[PadicAlgCl p] (word ep w).X),
      Moves ep Tp (p:=w) (q:=w) β →
      ∀ (θ : PadicAlgCl p) (k : ℕ), 0 < k → θ ^ k = 1 →
        LinkValue f p (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap) :=
  presented_link a ha sa e f (topological_lattice a ha sa e f data eg) p

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
