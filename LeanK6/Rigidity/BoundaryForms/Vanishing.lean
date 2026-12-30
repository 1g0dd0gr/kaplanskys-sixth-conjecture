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

public import LeanK6.Rigidity.BoundaryForms.FourRoots
public import LeanK6.Rigidity.BoundaryForms.RestrictionZero
public import LeanK6.Rigidity.Boundary.Cycles
public import LeanK6.Rigidity.Pentagon.Identity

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

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

abbrev FourZero (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) :=
  Vanishes (Nat.le_succ 2) (arrival D (Nat.le_succ 2) hi c)
    (arrival_semisimple D sem (Nat.le_succ 2) hi c) (arrivalClass D (Nat.le_succ 2) hi c)

theorem four_zero_iff (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) :
    FourZero D sem i hi c ↔ cls (restriction D c hi).period = 0 :=
  (vanishes_iff _ _ _ _).trans (arrival_zero D _ hi c)

theorem four_zero_differential (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) 3 hi
    FourZero D sem i hi c ↔ ∀ x v, Tangent.differential (stack r (Nat.le_succ 2))
      (restrictedForm D (spheres r) (Nat.le_succ 2) c hi) x v = 0 := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) 3 hi
  exact (vanishes_iff _ _ _ _).trans (arrival_differential_zero D sem _ hi c)

theorem row_principal (four : ∀ i hi c, FourZero D sem i hi c)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (c : Arrival C T p 3 i) :
    (u.pull (restriction D c hi).f).Principal :=
  BoundaryRigidity.row_principal D (spheres r) sem (fun k hk b _ =>
    (four_zero_iff D sem k hk b).mp (four k hk b)) i hi c

variable [Fintype ι] (μ : Integral ℂ J) [Module.Finite ℂ J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] LeanK6.GroundField.SplitAlg ℂ d)
  (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R (DiskAlg C T)]
  [IsScalarTower ℂ R (DiskAlg C T)]
  (hR : ∀ a : R, algebraMap R (DiskAlg C T) a ∈ invSpace (diskAct C T))

include sem μ hs hC e hR

theorem quotient_zero (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (A : Block D (Nat.le_succ 2) hi) (L : ChamberLift (chambers r)) :
    Vanishes (Nat.le_succ 2) A.coefficients A.semisimple A.cl := by
  apply (vanishes_iff _ _ _ _).mpr
  apply (A.zero_iff sem (anchorOf 3 hi)).mp
  exact (arrival_zero D _ hi _).mpr (anchor_vanishes_of_period D sem (chambers r) μ hs hC e R hR
    high i hi (Refinement.degree_comparisons D sem μ hs hC L)
    (Refinement.lemma_4_3 D sem μ hs hC L).2.1)

theorem proposition_4_4_contents (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (β : Fin 4 → ι → ℕ) (s : Coinvariants.Splitting (tally p) β)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (t : Coinvariants.contents C T 3 i = β)
    (c : Arrival C T p 3 i) (L : ChamberLift (chambers r)) : FourCurvesZero D i hi c := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  let : Fact (2 ≤ 3) := ⟨Nat.le_succ 2⟩
  let : Fact (2 ≤ p.length-1) := ⟨arity (Nat.le_succ 2) hi⟩
  let d := RootSpace.originFactors (cut C T 3 i) 3 r
  apply FourCurvesZero.from_one D sem i hi c d
  apply zero_on_disk D sem (Nat.le_succ 2) hi t c d μ hs hC s
  exact fun A => (quotient_zero D sem μ hs hC e R hR high _ (Coinvariants.hits_choice C T s) A L).cl

theorem proposition_4_4_curves (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) (L : ChamberLift (chambers r)) : FourCurvesZero D i hi c :=
  proposition_4_4_contents D sem μ hs hC e R hR high _
    ((Coinvariants.is_splitting C T 3 (tally p) i).mpr hi) i hi rfl c L

theorem proposition_4_4_charts (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) (L : ChamberLift (chambers r)) : FourChartZero D i hi c :=
  (FourCurvesZero.iff_charts D sem i hi c).mp
    (proposition_4_4_curves D sem μ hs hC e R hR high i hi c L)

theorem proposition_4_4_forms (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) (L : ChamberLift (chambers r)) : FourFormZero D i hi c :=
  (FourChartZero.iff_forms D sem i hi c).mp
    (proposition_4_4_charts D sem μ hs hC e R hR high i hi c L)

theorem proposition_4_4_slices (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) (L : ChamberLift (chambers r)) : FourSliceZero D sem i hi c :=
  (FourSliceZero.iff_forms D sem i hi c).mpr
    (proposition_4_4_forms D sem μ hs hC e R hR high i hi c L)

theorem proposition_4_4 (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) (L : ChamberLift (chambers r)) : FourZero D sem i hi c :=
  (FourSliceZero.iff_arrival D sem i hi c).mp (proposition_4_4_slices D sem μ hs hC e R hR high i hi c L)

end LeanK6.Divisibility.RootForms
end
