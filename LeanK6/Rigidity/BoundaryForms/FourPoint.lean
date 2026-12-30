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

public import LeanK6.Rigidity.BoundaryForms.Strata

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

def RootFourPointVanishing : Prop :=
  ∃ N : ℕ, ∀ p : List (Fin n), (∀ i, N ≤ tally p i) →
    ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
      (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
      (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
      (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))
      (i : (pieces (diagonal e) (T.doubled hs) 3).index)
      (hi : hits (diagonal e) (T.doubled hs) 3 (tally p) i)
      (c : Arrival (diagonal e) (T.doubled hs) p 3 i),
      FourSliceZero (diskPeriodLaw e T hs r hr p h y z hz)
        (paper_semisimple e T hs r hr p h y z hz) i hi c

def CurveFourPointVanishing : Prop :=
  ∃ N : ℕ, ∀ p : List (Fin n), (∀ i, N ≤ tally p i) →
    ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
      (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
      (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
      (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))
      (β : Fin 4 → Fin n → ℕ), Coinvariants.Splitting (tally p) β →
      OnSplitting (diskPeriodLaw e T hs r hr p h y z hz) β

theorem curve_four_point_of_cycles (covered : CoveredCycles e T hs) : CurveFourPointVanishing e T hs := by
  obtain ⟨R,R₀,R₁,R₂,R₃,hinv,N,high⟩ := covered
  let _ := R₀
  let _ := R₁
  let _ := R₂
  let _ := R₃
  refine ⟨N,fun p hp r _ hr h y z hz => ?_⟩
  have : Module.Finite ℂ J := Module.Finite.of_basis (splitBasis e)
  have hs₂ := Crossing.prod_involutive hs
  have : IsSemisimpleRing (J ⊗[ℂ] J) := LeanK6.TraceBounds.semisimple_of_involutive hs₂
  obtain ⟨μ⟩ := exists_integral (K:=ℂ) (H:=J ⊗[ℂ] J)
  exact proposition_4_4_strata _ (paper_semisimple e T hs r hr p h y z hz) μ hs₂
    (diagonal_curl e T hs) (tensorOfSplit ℂ d d e e) R hinv
    (high (tally p) hp) (RealLift.filled r)

theorem from_curves (h : CurveFourPointVanishing e T hs) : RootFourPointVanishing e T hs := by
  obtain ⟨N,w⟩ := h
  refine ⟨N,fun p hp r _ hr h y z hz i hi c => ?_⟩
  have s := (Coinvariants.is_splitting _ _ 3 (tally p) i).mpr hi
  exact (stratum_iff _ (paper_semisimple e T hs r hr p h y z hz) i hi c).mp
    ((w p hp r hr h y z hz _ s).2 i hi rfl c)

theorem root_four_point_of_cycles (covered : CoveredCycles e T hs) : RootFourPointVanishing e T hs :=
  from_curves e T hs (curve_four_point_of_cycles e T hs covered)

theorem to_cover (root : RootFourPointVanishing e T hs) : FourPointVanishing e T hs := by
  obtain ⟨N,hN⟩ := root
  refine ⟨N,fun p hp r _ hr h y z hz i hi c => ?_⟩
  have := fiber_finite (C:=diagonal e) (T:=T.doubled hs) (p:=p) 3 hi
  have sem := paper_semisimple e T hs r hr p h y z hz
  exact (four_zero_differential _ sem i hi c).mp
    ((FourSliceZero.iff_arrival _ sem i hi c).mp (hN p hp r hr h y z hz i hi c))

theorem of_cover (cover : FourPointVanishing e T hs) : RootFourPointVanishing e T hs := by
  obtain ⟨N,hN⟩ := cover
  refine ⟨N,fun p hp r _ hr h y z hz i hi c => ?_⟩
  have := fiber_finite (C:=diagonal e) (T:=T.doubled hs) (p:=p) 3 hi
  have sem := paper_semisimple e T hs r hr p h y z hz
  exact (FourSliceZero.iff_arrival _ sem i hi c).mpr
    ((four_zero_differential _ sem i hi c).mpr (hN p hp r hr h y z hz i hi c))

theorem four_point_of_cycles (covered : CoveredCycles e T hs) : FourPointVanishing e T hs :=
  to_cover e T hs (root_four_point_of_cycles e T hs covered)

theorem proposition_4_4_paper (ht : Function.Surjective (T.doubled hs).drinfeld) :
    FourPointVanishing e T hs :=
  four_point_of_cycles e T hs (_root_.Divisibility.InvariantHomology.disk_high e T hs ht)


end LeanK6.Divisibility.RootForms
end
