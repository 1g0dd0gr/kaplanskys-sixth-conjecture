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

public import Hironaka.Algebra.Local.Regular
public import Hironaka.Algebra.RegularSmooth.SmoothImpliesRegular
public import LeanK6.Rigidity.ResolutionOfPairs.AffineCharts
public import Mathlib.RingTheory.Smooth.Locus

@[expose] public section

/-!
# A smooth connected affine variety is integral

The regularity of every local ring over the smooth locus gives the local
domain hypothesis used in the idempotent argument.
-/

noncomputable section
namespace ResolutionCharts

theorem domain_of_smooth_connected {k A X : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [TopologicalSpace k] [T2Space k] [TopologicalSpace X] [ConnectedSpace X]
    (ρ : X → (A →ₐ[k] k)) (hρ : Function.Surjective ρ)
    (hc : ∀ a, Continuous (fun x => ρ x a)) :
    IsDomain A := by
  have : Algebra.FiniteType k A := Algebra.FiniteType.of_finitePresentation
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  apply domain_of_connected ρ hρ hc
  intro m hm
  have : Algebra.IsSmoothAt k m := by
    change (⟨m,hm.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus k A
    rw [Algebra.smoothLocus_eq_univ]
    exact Set.mem_univ _
  have : IsRegularLocalRing (Localization.AtPrime m) :=
    Algebra.IsSmoothAt.isRegularLocalRing (k := k) m
  infer_instance

end ResolutionCharts
end
