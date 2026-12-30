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

public import LeanK6.InvariantTensors.TensorOrbits.Density
public import LeanK6.InvariantTensors.TensorOrbits.Mixed
public import LeanK6.InvariantTensors.Contractions.DVR

/-!
# The schematic closure of the generic orbit (§5.3)

The restriction homomorphism sends a tensor variable to the corresponding
coefficient of the tuple at the universal point of G over the generic field.
Its range realizes the polynomial coordinate ring modulo the defining ideal.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial

variable {I J : Type*} [Fintype I] (d : I → ℕ) (s t : J → List I)
    {K E : Type*} [Field K] [Field E] (O : Type*) [CommRing O] [Algebra O K]
    (a : Coefficient d s t → K)

def tuple : Coefficient d s t → Coord d K :=
  mixed d s t (inc d K ∘ a) (entries d K)

theorem map_tuple (φ : Coord d K →+* E) :
    φ ∘ tuple d s t a = transformed d s t ((φ.comp (inc d K)) ∘ a) (φ ∘ entries d K) :=
  mixed_field d s t φ _ _

theorem point_tuple (ι : K →+* E) (g : GaugeIndex d → E) (hg : IsGauge d g) :
    point d ι g hg ∘ tuple d s t a = transformed d s t (ι ∘ a) g := by
  have he : (point d ι g hg).comp (inc d K) = ι := RingHom.ext (point_inc d ι g hg)
  rw [map_tuple,point_entries,he]

def restriction : MvPolynomial (Coefficient d s t) O →ₐ[O] Coord d K :=
  aeval (tuple d s t a)

abbrev model := (restriction d s t O a).range

def variableImage (i : Coefficient d s t) : model d s t O a :=
  ⟨tuple d s t a i, X i, aeval_X _ _⟩

theorem model_finite [Finite J] : Algebra.FiniteType O (model d s t O a) :=
  Algebra.FiniteType.of_surjective (restriction d s t O a).rangeRestrict
    (restriction d s t O a).rangeRestrict_surjective

theorem model_domain : IsDomain (model d s t O a) := by
  have := domain d K
  infer_instance

theorem algebraMap_model (x : O) :
    (algebraMap O (model d s t O a) x : Coord d K) =
      inc d K (algebraMap O K x) := rfl

theorem model_injective [IsDomain O] [IsFractionRing O K] :
    Function.Injective (algebraMap O (model d s t O a)) := by
  intro x y h
  exact IsFractionRing.injective O K (inc_injective d K (congrArg
    (fun z : model d s t O a => (z : Coord d K)) h))

theorem orbit_finite [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] :
    Algebra.FiniteType (model d s t O a) (Coord d K) := by
  have hB : Algebra.FiniteType O (Coord d K) :=
    Algebra.FiniteType.trans (fraction_finite_type O K) (coord_finite d K)
  exact Algebra.FiniteType.of_restrictScalars_finiteType O _ _

theorem restriction_point (ι : K →+* E) (g : GaugeIndex d → E) (hg : IsGauge d g)
    (P : MvPolynomial (Coefficient d s t) O) :
    point d ι g hg (restriction d s t O a P) =
      eval₂Hom (ι.comp (algebraMap O K)) (transformed d s t (ι ∘ a) g) P := by
  rw [restriction,aeval_eq_eval₂Hom,eval_comp,point_tuple]
  have he : (point d ι g hg).comp (algebraMap O (Coord d K)) = ι.comp (algebraMap O K) :=
    RingHom.ext fun x => point_inc d ι g hg (algebraMap O K x)
  rw [he]

theorem generic_fiber_zero [Infinite E] (ι : K →+* E) (z : Coord d K)
    (hz : ∀ g hg, point d ι g hg z = 0) : z = 0 :=
  coord_zero d (fun _ : Unit => ι)
    (fun x h => (map_eq_zero_iff ι ι.injective).mp (h ())) z (fun _ => hz)

theorem mem_ideal_iff [Infinite E] (ι : K →+* E) (P : MvPolynomial (Coefficient d s t) O) :
    P ∈ RingHom.ker (restriction d s t O a).toRingHom ↔
    ∀ g, IsGauge d g →
      eval₂Hom (ι.comp (algebraMap O K)) (transformed d s t (ι ∘ a) g) P = 0 := by
  change restriction d s t O a P = 0 ↔ _
  constructor
  · intro h g hg
    rw [← restriction_point d s t O a ι g hg,h,map_zero]
  intro h
  apply generic_fiber_zero d ι
  intro g hg
  rw [restriction_point,h g hg]

end LeanK6.IntegralTensors.Orbit.Split
