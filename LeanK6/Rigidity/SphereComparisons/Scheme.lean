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

public import LeanK6.Rigidity.SphereComparisons.RawPeriods
public import LeanK6.Rigidity.SphereComparisons.PresentedLink
public import LeanK6.Rigidity.SphereComparisons.Lattice
public import LeanK6.ColoredSpheres.RibbonOperators.TwistOrders
public import LeanK6.Rigidity.Cohomology.Scheme

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

/-!
§§4.6–5.1 on one resolved compactification of the affine scheme.

The vanishing at the ordered block is a consequence of the ordered period comparison.
For each word the arithmetic implication is only used on the specified resolved
compactification.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Algebraic
open LeanK6.IntegralTensors

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]

open LocalSystems.Common FourFaces

section Scheme

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=J)))

def HighScheme : Prop :=
  ∃ c : ℕ, ∀ (p : List (Fin n)) (h : 3 ≤ p.length), (∀ i, c ≤ tally p i) →
    OrderedSemisimple e T p ∧
      ∃ (D : InitialCompactification p h) (R : ResolvedCompactification D),
        R.Arithmetic e T hs p h 1

theorem lattice_of_scheme_periods [Nonempty (Fin n)]
    (H : Integral ℂ J) {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
    (ht : Function.Surjective (T.doubled hs).drinfeld)
    (raw : OrderedPeriodPrimitives e T hs) (high : HighScheme e T hs) :
    ∃ m, HighLattice e T m := by
  obtain ⟨a, van⟩ := raw_rigidity e T hs ht raw
  obtain ⟨b, arith⟩ := high
  refine ⟨max (max a b) 3, lattice_of_spheres e T hs (max a b) ?_⟩
  intro p h count
  obtain ⟨ord, _, R, eg⟩ := arith p h (fun i => (max_le_iff.mp (count i)).2)
  have rigid := (Cochain.rigid_iff _).mpr
    (van p (fun i => (max_le_iff.mp (count i)).1) r hr h 1)
  exact lattice_of_scheme e T hs H p h 1 hr ord rigid R eg

end Scheme

open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.TraceBounds Module
open BuildDouble BuildDouble.OrdinaryChange
open scoped Classical

variable {A ι : Type} [Ring A] [HopfAlgebra (AlgebraicClosure ℚ) A]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (a : Basis ι (AlgebraicClosure ℚ) A) (ha : Fits a t)
  (sa : Function.Involutive (HopfAlgebra.antipode (AlgebraicClosure ℚ) (A:=A)))
  (e : Presented t (LeanK6.Power.Half.read a) ≃ₐ[AlgebraicClosure ℚ] SplitAlg (AlgebraicClosure ℚ) d)
  (f : AlgebraicClosure ℚ →+* ℂ)

def ComplexScheme : Prop :=
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  letI := DoubleOperations.hopf b hb sb (splitBasis ec)
  let Tc := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  OrderedPeriodPrimitives ec Tc hs ∧ HighScheme ec Tc hs

theorem scheme_lattice [Nonempty (Fin n)]
    (data : ComplexScheme a ha sa e f) :
    ComplexLattice a ha sa e f := by
  letI : Algebra (AlgebraicClosure ℚ) ℂ := f.toAlgebra
  letI := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  letI := DoubleOperations.hopf b hb sb (splitBasis ec)
  let Tc := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  have h : OrderedPeriodPrimitives ec Tc hs ∧ HighScheme ec Tc hs := data
  letI : Module.Finite ℂ (Presented t (LeanK6.Power.Half.read b)) := Module.Finite.of_basis (splitBasis ec)
  letI : IsSemisimpleRing (Presented t (LeanK6.Power.Half.read b)) :=
    LeanK6.TraceBounds.semisimple_of_involutive hs
  obtain ⟨H⟩ := exists_integral (K:=ℂ) (H:=Presented t (LeanK6.Power.Half.read b))
  obtain ⟨r, hpos, hr⟩ := Tc.twist_exponent ec hs
  letI : NeZero r := ⟨Nat.ne_of_gt hpos⟩
  obtain ⟨m, high⟩ := lattice_of_scheme_periods ec Tc hs H hr
    (doubled_surj b hb sb (splitBasis ec)) h.1 h.2
  exact ⟨H, m, high⟩

theorem scheme_link [Nonempty (Fin n)]
    (data : ComplexScheme a ha sa e f)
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
  presented_link a ha sa e f (scheme_lattice a ha sa e f data) p

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
