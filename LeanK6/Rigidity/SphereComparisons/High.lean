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

public import LeanK6.Rigidity.SphereComparisons.Sphere
public import LeanK6.Rigidity.PeriodMaps.OrderedChamber
public import LeanK6.ColoredSpheres.RelativeHomology.Lists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6100

/-!
§§3.4–4.5. The high-content cutoff on the doubled sphere block.

The assumptions separate the local comparison in degree three, the homogeneous
representative maps, and the realization of each class by a canonical form with its
ordered boundary and corner data.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace FourFaces Canonical
open ColoredDisk ColoredDisk.FramedLifts

variable {n : ℕ}

section Ordered
variable (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) (r : ℕ)

def orderedRoot : Subgroup
    (FundamentalGroup (SphereSpace p h) (sphereBase p h y) ⧸
      relations p r (framedSpherePush p h y)) :=
  ((DiskBraids.pure (DiskBraids.colored p)).comap (FramedLifts.forget p)).map
    (toRoot p r (framedSpherePush p h y))

theorem ordered_finite : (orderedRoot p h y r).FiniteIndex := by
  letI := DiskBraids.pure_finite p
  have onto : Function.Surjective (toRoot p r (framedSpherePush p h y)) :=
    (QuotientGroup.mk'_surjective _).comp (framedSpherePush_surjective p h y)
  exact Subgroup.FiniteIndex.map_of_surjective
    ((DiskBraids.pure (DiskBraids.colored p)).comap (FramedLifts.forget p)) onto

end Ordered

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)

local notation "ρ" => fun (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) =>
  Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)

theorem root_from_chambers (p : List (Fin n)) (h : 3 ≤ p.length)
    (y : Special.SL (Fin p.length))
    {B C D : Type*} [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module k D]
    (b₃ : C →ₗ[k] B) (b₄ : D →ₗ[k] C) (R₃ : Submodule k C)
    (hh : LinearMap.ker b₃ ≤ R₃ ⊔ LinearMap.range b₄)
    (model : ∀ u : Period k _ (Module.Dual k (invSpace (doubleWord e p).act)),
      u.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr) → Nonempty
        (OrderedChamber r p.length (orderedRoot p h y r) u b₃ b₄ R₃)) :
    Rigid (ρ p h y) := by
  letI := ordered_finite p h y r
  intro u hu
  obtain ⟨x⟩ := model u hu
  exact x.principal hh

section High
variable [Nonempty (Fin n)]
  {R M N ι γ : Type*} [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module k N] [IsScalarTower k R N] [Fintype ι] [Finite γ]
  (a : Ideal R) (f : M →ₗ[R] N)
  (data : LeanK6.ColoredSpheres.Homogeneous (N:=N) k (Fin n) ι γ a) (hf : SurjAway a f)
  {C₂ C₃ C₄ : (Fin n → ℕ) → Type*}
  [∀ α, AddCommGroup (C₂ α)] [∀ α, AddCommGroup (C₃ α)] [∀ α, AddCommGroup (C₄ α)]
  [∀ α, Module k (C₂ α)] [∀ α, Module k (C₃ α)] [∀ α, Module k (C₄ α)]
  (d₃ : ∀ α, C₃ α →ₗ[k] C₂ α) (d₄ : ∀ α, C₄ α →ₗ[k] C₃ α)
  (R₃ : ∀ α, Submodule k (C₃ α))
  (cmp : ∀ α, ChainComparison f (data.proj α) (d₃ α) (d₄ α) (R₃ α))
  (m : ℕ)
  (model : ∀ (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
    5 ≤ p.length → (∀ i, m ≤ tally p i) →
    ∀ u : Period k _ (Module.Dual k (invSpace (doubleWord e p).act)),
    u.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr) → Nonempty (OrderedChamber r p.length (orderedRoot p h y r) u
      (d₃ (tally p)) (d₄ (tally p)) (R₃ (tally p))))

include hf cmp model

theorem high_cohomology :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (ρ p h y)) := by
  obtain ⟨c, hc⟩ := highChains a f data hf d₃ d₄ R₃ cmp
  refine ⟨max c (max 5 m), ?_⟩
  intro p hp h y
  have hh := hc (tally p) (fun i => (max_le_iff.mp (hp i)).1)
  have hm (i) := max_le_iff.mp (max_le_iff.mp (hp i)).2
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have five : 5 ≤ p.length := (hm i).1.trans List.count_le_length
  apply (Cochain.rigid_iff _).mp
  exact root_from_chambers e T hs hr p h y _ _ _ hh
    (model p h y five (fun j => (hm j).2))

end High

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
