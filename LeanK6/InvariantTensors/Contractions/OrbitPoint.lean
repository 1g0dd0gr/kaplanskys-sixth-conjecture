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

public import LeanK6.InvariantTensors.Contractions.CurvePoint
public import LeanK6.InvariantTensors.Contractions.FiberPoint
public import LeanK6.InvariantTensors.Contractions.Generic

/-! # Integral point in the image of a dominant generic orbit (§5.3) -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors

variable {p : ℕ} [Fact p.Prime] {O K A B : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra (PadicInt p) O] [Algebra (PadicInt p) K] [Algebra (Padic p) K]
    [IsScalarTower (PadicInt p) O K] [IsScalarTower (PadicInt p) (Padic p) K]
    [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A]
    [CommRing B] [IsDomain B]

/-- Given an orbit ring A, its inclusion in B and a uniformizer that
is not a unit in A, obtain a point upstairs sending A to integral values.
The restriction on the base is the specified embedding. -/
theorem orbit_point (ι : K →ₐ[Padic p] PadicAlgCl p)
    (hinj : Function.Injective (algebraMap O A))
    (f : A →+* B) (hf : Function.Injective f) (hft : f.FiniteType)
    (π : O) (hπ : Irreducible π) (hu : ¬ IsUnit (algebraMap O A π)) :
    ∃ ψ : B →+* PadicAlgCl p, (∀ r, ψ (f (algebraMap O A r)) = ι (algebraMap O K r)) ∧
      ∀ x, ‖ψ (f x)‖ ≤ 1 := by
  have hA := Algebra.FiniteType.isNoetherianRing O A
  have hn : algebraMap O A π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ.ne_zero
  obtain ⟨m,hm,hm'⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap O A π})
    (mt Ideal.span_singleton_eq_top.mp hu)
  have hπm : algebraMap O A π ∈ m := hm' (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨q,Q,hq,hQ,hv,hqm,hqπ,hd⟩ := curve_in_image f hf hft m _ hn hπm
  let D := A ⧸ q
  let r := Ideal.Quotient.mk q
  let n := m.map r
  have hn : n.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hqm)
  have hqd : algebraMap O D π ≠ 0 :=
    fun h => hqπ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmn : algebraMap O D π ∈ n := Ideal.mem_map_of_mem r hπm
  obtain ⟨j,hj,hb⟩ := curve_embedding ι n hd π hπ hqd hmn
  obtain ⟨ψ,hψ⟩ := point_above_prime f hft q Q hv (algebraMap D (FractionRing D))
    (IsFractionRing.injective D _) j
  refine ⟨ψ,fun x => (hψ _).trans (hj x),fun x => ?_⟩
  rw [hψ]
  exact hb _

end LeanK6.IntegralTensors
