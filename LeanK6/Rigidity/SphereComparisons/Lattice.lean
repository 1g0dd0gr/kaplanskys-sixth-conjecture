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

public import LeanK6.Rigidity.SphereComparisons.PostLattice
public import LeanK6.Rigidity.SphereComparisons.Units

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6400
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6400

/-!
A common integral form of the full sphere representation supplies the lattice in the
closed-braid calculation of §5.1.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts FourFaces

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} [Nonempty (Fin n)] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=J)))
  (H : Integral ℂ J) {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)

theorem lattice_of_spheres (m : ℕ)
    (high : ∀ (p : List (Fin n)) (h : 3 ≤ p.length), (∀ i, m ≤ tally p i) →
      ∃ L : Submodule ℤ (invSpace (word e p).act), L.FG ∧
        Submodule.span ℂ (L : Set (invSpace (word e p).act)) = ⊤ ∧
        ∀ g, Set.BijOn (fullLinear e T hs p h 1 g) L L) :
    HighLattice e T (max m 3) := by
  intro w count u
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have hw : 3 ≤ w.length := (max_le_iff.mp (count i)).2.trans List.count_le_length
  obtain ⟨L, fg, span, stable⟩ := high w hw (fun i => (max_le_iff.mp (count i)).1)
  have h := stable (framedSpherePush w hw 1 (braid w u))
  rw [full_read, framedAction_braid] at h
  exact ⟨L, fg, span, h⟩

include H in
theorem lattice_of_comparison (m : ℕ) (high : HighComparison e T hs hr m) :
    HighLattice e T (max m 3) := by
  apply lattice_of_spheres e T hs m
  intro w hw count
  obtain ⟨ord, rig, geo⟩ := high w hw count
  exact commonInvariantLattice e T hs H hr w hw 1 ord rig geo

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
