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

public import LeanK6.Rigidity.SphereComparisons.Closed
public import LeanK6.Rigidity.SphereComparisons.OrdinaryChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

/-! §5.1 for the two scalar extensions of a single presentation.

The integral and invariant lattices live on the complex side. The
multiplicity matrices in both specializations use the algebraic basis.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open LeanK6.IntegralTensors

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]

open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.TraceBounds Module
open BuildDouble BuildDouble.OrdinaryChange
open scoped Classical

variable {A ι : Type} [Ring A] [HopfAlgebra (AlgebraicClosure ℚ) A]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (a : Basis ι (AlgebraicClosure ℚ) A) (ha : Fits a t)
  (sa : Function.Involutive (HopfAlgebra.antipode (AlgebraicClosure ℚ) (A:=A)))
  (e : Presented t (read a) ≃ₐ[AlgebraicClosure ℚ] SplitAlg (AlgebraicClosure ℚ) d)
  (f : AlgebraicClosure ℚ →+* ℂ)

def ComplexLattice : Prop :=
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  letI := DoubleOperations.hopf b hb sb (splitBasis ec)
  ∃ (_H : Integral ℂ (Presented t (read b))) (m : ℕ),
    HighLattice ec (Rmatrix b hb sb (splitBasis ec)) m

theorem presented_link
    (data : ComplexLattice a ha sa e f)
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
        LinkValue f p (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap) := by
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI : Algebra (AlgebraicClosure ℚ) (PadicAlgCl p) := (localEmbedding p).toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  letI := inputHopf (K:=PadicAlgCl p) a ha
  let c := inputBasis (K:=ℂ) a
  let hc := input_fits (K:=ℂ) a ha
  let sc := input_involutive (K:=ℂ) a ha sa
  let b := inputBasis (K:=PadicAlgCl p) a
  let hb := input_fits (K:=PadicAlgCl p) a ha
  let sb := input_involutive (K:=PadicAlgCl p) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  let ep := specializedSplit (K:=PadicAlgCl p) a ha e
  letI := DoubleOperations.hopf a ha sa (splitBasis e)
  letI := DoubleOperations.hopf c hc sc (splitBasis ec)
  letI := DoubleOperations.hopf b hb sb (splitBasis ep)
  let Tc := Rmatrix c hc sc (splitBasis ec)
  let hs := DoubleOperations.square c hc sc (splitBasis ec)
  have lattices : ∃ (_H : Integral ℂ (Presented t (read c))) (m : ℕ),
      HighLattice ec Tc m := data
  obtain ⟨H, m, high⟩ := lattices
  exact link_value f p e (Rmatrix a ha sa (splitBasis e))
    ec Tc hs H m high ep (Rmatrix b hb sb (splitBasis ep))
    (specialize (K:=ℂ) a ha sa e) (specialize (K:=PadicAlgCl p) a ha sa e)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
