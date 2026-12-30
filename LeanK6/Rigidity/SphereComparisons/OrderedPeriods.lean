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

public import LeanK6.Rigidity.SphereComparisons.DualBlock
public import LeanK6.Rigidity.SphereComparisons.CohomologyOnSchemes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

/-!
Semisimplicity for the dual double in the canonical forms on the
ordered tree gives the ordered semisimplicity hypothesis of §4.6.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Algebraic
open LeanK6.IntegralTensors

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]

open LocalSystems.Common FourFaces

open Constituent

theorem ordered_of_periods [Nonempty (Fin n)] {J : Type*}
    [Ring J] [HopfAlgebra ℂ J] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=J)))
    (geom : OrderedPeriodPrimitives e T hs) : OrderedBlocks e T := by
  letI : Module.Finite ℂ J := Module.Finite.of_basis (splitBasis e)
  letI : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  obtain ⟨H⟩ := exists_integral (K:=ℂ) (H:=J)
  obtain ⟨r, pos, hr⟩ := T.twist_exponent e hs
  letI : NeZero r := ⟨Nat.ne_of_gt pos⟩
  refine ⟨5, ?_⟩
  intro p h count
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have hp : 5 ≤ p.length := (count i).trans List.count_le_length
  let R := doubleSphereRoot e T hs p h 1 hr
  let z := ordinary (Adjoint.dualAction R)
  obtain ⟨o⟩ := geom r hr p h 1 hp z rfl
  apply ordered_of_dual e T hs H p h 1 hr o.ordered
  change ((z.pull (orderedRoot p h 1 r).subtype).pull o.ordered.toMonoidHom).SplitAction
  rw [o.identify]
  exact o.tree.semi o.root

open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.TraceBounds Module
open BuildDouble BuildDouble.OrdinaryChange
open scoped Classical

variable {A ι : Type} [Ring A] [HopfAlgebra (AlgebraicClosure ℚ) A]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (a : Basis ι (AlgebraicClosure ℚ) A) (ha : Fits a t)
  (sa : Function.Involutive (HopfAlgebra.antipode (AlgebraicClosure ℚ) (A:=A)))
  (e : Presented t (LeanK6.Power.Half.read a) ≃ₐ[AlgebraicClosure ℚ] SplitAlg (AlgebraicClosure ℚ) d)
  (f : AlgebraicClosure ℚ →+* ℂ)

def ComplexRaw : Prop :=
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  letI := DoubleOperations.hopf b hb sb (splitBasis ec)
  let Tc := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  OrderedPeriodPrimitives ec Tc hs

theorem periods_of_raw [Nonempty (Fin n)] (geom : ComplexRaw a ha sa e f) :
    ComplexPeriods a ha sa e f := by
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  letI := DoubleOperations.hopf b hb sb (splitBasis ec)
  let Tc := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  have h : OrderedPeriodPrimitives ec Tc hs := geom
  exact ⟨h, ordered_of_periods ec Tc hs h⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
