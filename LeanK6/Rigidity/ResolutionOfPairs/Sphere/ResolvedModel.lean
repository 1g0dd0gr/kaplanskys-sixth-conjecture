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

public import LeanK6.Rigidity.ResolutionOfPairs.Compactification
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.SchemeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Resolution of the framed spherical quotient

The affine smoothness theorem for finite free quotients and connectedness
identify the initial projective model of the variety in §4.6. The resulting
regular functions supply a linear system on that model. On the closure,
the polynomial normal-crossing charts give the holomorphic transverse discs.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.SphereDescent Algebraic LinearSystem
open scoped Classical

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}

theorem resolvedCompactification
    (D : InitialCompactification p h) : Nonempty (ResolvedCompactification D) :=
  resolvedCompactification_of_center
    (fun {_} _ π _ => ResolutionCharts.exists_resolution_center π) D

open AlgebraicGeometry CategoryTheory in
/-- The open immersion and smooth compactification with simple normal-crossing
boundary in §4.6, over the complex numbers. -/
theorem scheme_of_resolution (p : List α) (h : 3 ≤ p.length) :
    ∃ (Z : Scheme.{0}) (π : Z ⟶ Spec (CommRingCat.of ℂ))
      (j : Spec (CommRingCat.of (invariantRing p h)) ⟶ Z) (E : Z.IdealSheafData),
      IsProper π ∧ Smooth π ∧ IsOpenImmersion j ∧ DenseRange j ∧
        j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ (invariantRing p h))) ∧
        E.IsSncBoundary ∧ (E.support : Set Z) = (Set.range j)ᶜ := by
  obtain ⟨R⟩ := resolvedCompactification (initialCompactification p h)
  have := R.smooth
  exact ⟨R.Z,R.π,R.j,R.E,R.proper,SmoothOfRelativeDimension.smooth R.m R.π,
    R.immersion,R.dense,R.base,R.snc,R.support⟩

theorem exists_linearSystem_polynomialSNC (D : InitialCompactification p h) :
    ∃ L : LinearSystem p h D, L.PolynomialSNC := by
  obtain ⟨R⟩ := resolvedCompactification D
  exact ⟨R.L,R.m,R.polynomial⟩

theorem logModel_of_resolution (p : List α) (h : 3 ≤ p.length) : LogModel p h := by
  obtain ⟨R⟩ := resolvedCompactification (initialCompactification p h)
  exact R.logModel

theorem models_of_resolution :
    ∀ {a : ℕ} (w : List (Fin a)) (h₅ : 5 ≤ w.length),
      LogModel w (Nat.le_trans (by decide : 3 ≤ 5) h₅) :=
  by
    intro a w h₅
    exact logModel_of_resolution w _

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
