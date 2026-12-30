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

public import LeanK6.Rigidity.Boundary.CohomologicalRigidity
public import LeanK6.Rigidity.Monodromy.Model
public import LeanK6.Rigidity.FiniteBoundaryMonodromy

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace
open BuildDouble BuildDouble.OrdinaryChange
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart SphericalChart.Algebraic LocalSystems.Common FourFaces LeanK6.AllWords

local notation "Q̄" => AlgebraicClosure ℚ

/-- On the smooth SNC model, the arithmetic implication is required
for each constituent of the ordered semisimple and rigid systems. -/
def OnSphere : Question := fun {_} _ _ {m} {_} _ e T hs =>
  ∀ (p : List (Fin m)) (h : 3 ≤ p.length)
    (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1), OrderedSemisimple e T p →
    Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h 1 hr)) →
    ∀ {D : InitialCompactification p h} {R : ResolvedCompactification D}
      (C : SchemeCoordinates R), ResolutionCharts.HasProjectiveEmbedding R.π →
        C.PointArithmetic e T hs p h 1

/-- The finite-boundary criterion applies to the sphere representations. -/
theorem sphere_criterion_of_boundary_integrality (criterion : FiniteBoundaryIntegrality) : OnDoubles OnSphere := by
  intro H _ _ _ _ n d _ a ha m c _ e f _ _ _ _ _ _ _ p h _ _ _ _ _ _ _ C proj
  exact point_arithmetic_of_integrality _ _ _ p h 1 C proj (integrality_of_finite_boundary_criterion criterion)

/-- The conclusion of Proposition 4.6. It concerns *all* multiplicities
and all elements of the framed sphere mapping class group. -/
def UnitSpectrum : Question := fun {_} _ _ {m} {_} _ e T hs =>
  ∀ (p : List (Fin m)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (g : FramedMotion.SmoothTangentClasses p) (z : ℂ),
    Module.End.HasEigenvalue (mappingLinear e T hs p h y g) z →
      z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹

/-- §4.6. Theorem 4.5 is used only on highly populated spheres.
The arithmetic criterion is applied on a smooth resolution, once the
cohomological and monodromy conditions have been proved. -/
theorem units_of_rigidity {J : Type} [Ring J] [HopfAlgebra ℂ J]
    {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
    (ec : J ≃ₐ[ℂ] SplitAlg ℂ c) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (rigidity : BoundaryRigidity.SphereRigidity ec T hs) (model : OnSphere ec T hs) :
    UnitSpectrum ec T hs := by
  let : Module.Finite ℂ J := Module.Finite.of_basis (splitBasis ec)
  let : IsSemisimpleRing J := semisimple_of_involutive hs
  obtain ⟨Λ⟩ := exists_integral (K:=ℂ) (H:=J)
  obtain ⟨r,hpos,hr⟩ := T.twist_exponent ec hs
  let : NeZero r := ⟨hpos.ne'⟩
  obtain ⟨C₁,van⟩ := rigidity
  have high : HighUnits ec T hs C₁ := by
    intro p h count u
    have ord : OrderedSemisimple ec T p :=
      ordered_of_dual ec T hs Λ p h 1 hr (MulEquiv.refl _)
        (semisimple_blocks ec T hs r hr p h 1)
    have rigid := (Cochain.rigid_iff _).mpr
      ((BoundaryRigidity.classComparison ec T hs p h 1 hr).toEquiv.subsingleton_congr.mpr
        (van p count r hr h 1))
    obtain ⟨R,proj,⟨C⟩⟩ := exists_projectiveCoordinates (initialCompactification p h)
    have arith := model p h r hr ord rigid C proj
    obtain ⟨L,fg,span,stable⟩ :=
      lattice_of_points ec T hs Λ p h 1 hr ord rigid C arith
    exact lattice_eigen ⟨L,fg,span,stable u⟩
  -- Add dual pairs in a disjoint disk. The original block is a summand.
  intro p h y g z hz
  exact sphere_units_of_high ec T hs Λ _ high p h y
    ((FramedMotion.vectorIdentify p h y).symm g) z hz

namespace Argument

/-- Theorem 4.5 + the arithmetic criterion → Proposition 4.6. -/
theorem spectrum (h : OnDoubles BoundaryRigidity.SphereRigidity) (arithmetic : OnDoubles OnSphere) :
    OnDoubles UnitSpectrum := by
  intro H _ _ _ _ n d _ a ha m c _ e f _ _ _ _ _ _ _
  exact units_of_rigidity _ _ _ (h H n d a ha m c e f) (arithmetic H n d a ha m c e f)

end Argument

/-- **Proposition 4.6.** Let α have at least three markings. Then all
eigenvalues of the action of each element of Γ_α on V_α are algebraic units,
i.e. each eigenvalue is nonzero and is an algebraic integer together with its inverse. -/
theorem proposition_4_6 (input : OnDoubles OnSphere)
    {H : Type} [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
    {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
    (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) (f : Q̄ →+* ℂ) :
    letI : Algebra Q̄ ℂ := f.toAlgebra
    letI := inputHopf (K:=ℂ) a ha
    let b := inputBasis (K:=ℂ) a
    let hb := input_fits (K:=ℂ) a ha
    let sb := input_involutive (K:=ℂ) a ha (antipode_involutive (K := Q̄) (H := H))
    let ec := specializedSplit (K:=ℂ) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ec)
    let T := Rmatrix b hb sb (splitBasis ec)
    let hs := DoubleOperations.square b hb sb (splitBasis ec)
    ∀ (p : List (Fin m)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
      (g : FramedMotion.SmoothTangentClasses p) (z : ℂ),
      Module.End.HasEigenvalue (mappingLinear ec T hs p h y g) z →
        z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  exact Argument.spectrum (@theorem_4_5) input H n d a ha m c e f

end LeanK6.Divisibility
