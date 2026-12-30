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

public import LeanK6.Rigidity.SphereComparisons.IntervalDisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7000

/-! §4.5.  When the ordered geometric comparisons are available for
every admissible twist exponent, a single Hochschild degree cutoff
works for all exponents, integral choices and base points. -/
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

local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "χ" => diskAct C 𝓣

def AllIntervals : Prop :=
  ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1),
    ∃ μ : Integral k (J ⊗[k] J),
      ∀ (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
      5 ≤ p.length →
      ∀ z : Period k _ (Module.Dual k (invSpace (doubleWord e p).act)),
        z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr) →
          ∃ x : OrderedIntervals χ 𝓣 μ r p.length (orderedRoot p h y r) z,
            homogeneousIntervals C 𝓣 (tally p) x

theorem all_to_disk (geom : AllIntervals e T hs)
    (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1) :
    DiskPeriods e T hs hr := by
  obtain ⟨μ, hμ⟩ := geom r hr
  exact periods_from_intervals e T hs hr
    ⟨μ, 0, fun p h y hp _ => hμ p h y hp⟩

theorem uniform_rigidity [Nonempty (Fin n)] [IsAlgClosed k]
    (ht : Function.Surjective (T.doubled hs).drinfeld)
    (geom : AllIntervals e T hs) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (Adjoint.dualAction
          (doubleSphereRoot e T hs p h y hr))) := by
  obtain ⟨R, R₀, R₁, R₂, R₃, hinv, high⟩ := disk_high e T hs ht
  letI := R₀
  letI := R₁
  letI := R₂
  letI := R₃
  obtain ⟨c, hc⟩ := high
  refine ⟨max c 5, ?_⟩
  intro p hp r _ hr h y
  have hh := hc (tally p) (fun i => (max_le_iff.mp (hp i)).1)
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have five : 5 ≤ p.length := (max_le_iff.mp (hp i)).2.trans List.count_le_length
  letI := ordered_finite p h y r
  apply (Cochain.rigid_iff _).mp
  intro z hz
  obtain ⟨μ, samples⟩ := geom r hr
  obtain ⟨x, homogeneous⟩ := samples p h y five z hz
  haveI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have hs₂ := Crossing.prod_involutive hs
  have turn := disk_curl C 𝓣 hs₂ (diagonal_curl e T hs)
  obtain ⟨q, hq⟩ := x.chamber (tensorOfSplit k d d e e) hs₂ (disk_compat C 𝓣) turn R hinv
  exact principal_of_degree C 𝓣 R (tally p) q
    (hq.symm ▸ homogeneous_read C 𝓣 (tally p) x homogeneous) hh

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
