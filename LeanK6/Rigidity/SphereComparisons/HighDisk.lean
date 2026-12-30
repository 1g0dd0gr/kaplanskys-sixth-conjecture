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

public import LeanK6.Rigidity.SphereComparisons.High
public import LeanK6.Rigidity.PeriodMaps.Projected
public import LeanK6.ColoredSpheres.RibbonOperators.High
public import LeanK6.ColoredSpheres.RibbonOperators.FactRev

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6000

/-!
§4.5 for the disk algebra of the doubled theory. Its Hochschild
comparison combines with the ordered restrictions, canonical one-forms,
and a chamber with the prescribed corner data for each class.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace FourFaces Canonical Unpack
open ColoredDisk ColoredDisk.FramedLifts

universe u v
variable {k : Type u} {J : Type v} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)

local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "B" => DiskAlg C 𝓣
local notation "χ" => diskAct C 𝓣
local notation "ρ" => fun (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) =>
  Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)

def DiskPeriods : Prop :=
  ∃ m : ℕ, ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B],
    (∀ x : R, algebraMap R B x ∈ invSpace χ) →
    ∀ (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
    5 ≤ p.length → (∀ i, m ≤ tally p i) →
    ∀ z : Period k _ (Module.Dual k (invSpace (doubleWord e p).act)), z.T = ρ p h y →
      ∃ q : OrderedChamber r p.length (orderedRoot p h y r) z
        (b₃ k B) (b₄ k B) (centralTensors k B R),
        Weight C 𝓣 (tally p) q.ch.ξ

theorem high_disk [Nonempty (Fin n)] [IsAlgClosed k]
    (ht : Function.Surjective (T.doubled hs).drinfeld)
    (periods : DiskPeriods e T hs hr) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (ρ p h y)) := by
  obtain ⟨R, R₀, R₁, R₂, R₃, hinv, high⟩ := disk_high e T hs ht
  letI := R₀
  letI := R₁
  letI := R₂
  letI := R₃
  obtain ⟨c, hc⟩ := high
  obtain ⟨m, model⟩ := periods
  refine ⟨max c (max 5 m), ?_⟩
  intro p hp h y
  have hh := hc (tally p) (fun i => (max_le_iff.mp (hp i)).1)
  have hm (i) := max_le_iff.mp (max_le_iff.mp (hp i)).2
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have five : 5 ≤ p.length := (hm i).1.trans List.count_le_length
  letI := ordered_finite p h y r
  apply (Cochain.rigid_iff _).mp
  intro z hz
  obtain ⟨q, hξ⟩ := model R hinv p h y five (fun j => (hm j).2) z hz
  exact principal_of_degree C 𝓣 R (tally p) q hξ hh

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
