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

public import LeanK6.Rigidity.SphereComparisons.HighDisk
public import LeanK6.Rigidity.PeriodMaps.IntervalProgram
public import LeanK6.ColoredSpheres.RibbonOperators.FuseTurn
public import LeanK6.ColoredSpheres.RibbonOperators.DiskBraid
public import LeanK6.Divisibility.TensorProducts.SplitTensor
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 6600

/-!
§§4.2–4.5. Restriction to the ordered subgroup and descent to interval germs in the
doubled disk algebra. The chamber identities and the four-point affine coboundary are
consequences.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace FourFaces Canonical
open ColoredDisk ColoredDisk.FramedLifts
open scoped TensorProduct

variable {k : Type} {J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)

local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "χ" => diskAct C 𝓣
local notation "ρ" => fun (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) =>
  Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)

def IntervalPeriods : Prop :=
  ∃ (μ : Integral k (J ⊗[k] J)) (m : ℕ),
    ∀ (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
    5 ≤ p.length → (∀ i, m ≤ tally p i) →
    ∀ z : Period k _ (Module.Dual k (invSpace (doubleWord e p).act)), z.T = ρ p h y →
      ∃ x : OrderedIntervals χ 𝓣 μ r p.length (orderedRoot p h y r) z,
        homogeneousIntervals C 𝓣 (tally p) x

theorem periods_from_intervals
    (geom : IntervalPeriods e T hs hr) :
    DiskPeriods e T hs hr := by
  obtain ⟨μ, m, samples⟩ := geom
  refine ⟨m, ?_⟩
  intro R _ _ _ _ hR p h y five hp z hz
  obtain ⟨x, homogeneous⟩ := samples p h y five hp z hz
  haveI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have hs₂ := Crossing.prod_involutive hs
  have ht := disk_curl C 𝓣 hs₂ (diagonal_curl e T hs)
  obtain ⟨c, hc⟩ := x.chamber (tensorOfSplit k d d e e) hs₂ (disk_compat C 𝓣) ht R hR
  exact ⟨c, hc.symm ▸ homogeneous_read C 𝓣 (tally p) x homogeneous⟩

theorem high_from_intervals [Nonempty (Fin n)] [IsAlgClosed k]
    (ht : Function.Surjective (T.doubled hs).drinfeld)
    (geom : IntervalPeriods e T hs hr) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (ρ p h y)) :=
  high_disk e T hs hr ht
    (periods_from_intervals e T hs hr geom)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
