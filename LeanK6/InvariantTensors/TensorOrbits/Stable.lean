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

public import LeanK6.InvariantTensors.TensorOrbits.Coaction
public import LeanK6.InvariantTensors.TensorOrbits.Torsion

/-!
# Stability of the schematic orbit closure (§5.3)

On the generic fibre the equation follows by composing two group elements.
After inverting the uniformizer the equality can be checked on points.
Torsion freeness of O[G] ⊗ O[Z] descends it to the integral model.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial
open scoped TensorProduct

variable {I J : Type*} [Fintype I] (d : I → ℕ) (s t : J → List I)
    {K : Type*} [Field K] [Infinite K] (O : Type*) [CommRing O] [Algebra O K]
    (a : Coefficient d s t → K)

abbrev GroupPoints (K : Type*) [Field K] := {g : GaugeIndex d → K // IsGauge d g}

def orbitPoint (g : GroupPoints d K) : model d s t O a →+* K :=
  (point d (RingHom.id K) g.val g.property).comp (model d s t O a).val.toRingHom

theorem orbitPoint_base (g : GroupPoints d K) :
    (orbitPoint d s t O a g).comp (algebraMap O (model d s t O a)) = algebraMap O K :=
  RingHom.ext fun x => point_inc d (RingHom.id K) g.val g.property (algebraMap O K x)

theorem orbitPoint_variables (g : GroupPoints d K) :
    orbitPoint d s t O a g ∘ variableImage d s t O a = transformed d s t a g.val :=
  point_tuple d s t a (RingHom.id K) g.val g.property

theorem orbitPoint_separates (z : model d s t O a)
    (h : ∀ g, orbitPoint d s t O a g z = 0) : z = 0 := by
  apply Subtype.ext
  exact generic_fiber_zero d (RingHom.id K) z.val (fun g hg => h ⟨g,hg⟩)

variable [IsDomain O] [IsFractionRing O K]

theorem stable_generic {D : Type*} [CommRing D] (π : O) (hπ : π ≠ 0)
    (P : MvPolynomial (Coefficient d s t) O)
    (hP : P ∈ RingHom.ker (restriction d s t O a).toRingHom)
    (φ : model d s t O a →+* D) (ψ : Coord d O →+* D)
    (hu : IsUnit (φ (algebraMap O (model d s t O a) π))) :
    moved d s t (φ.comp (algebraMap O (model d s t O a))) (φ ∘ variableImage d s t O a)
      (ψ ∘ entries d O) P = 0 := by
  let A := model d s t O a
  let c := algebraMap O A π
  let B := Localization.Away c
  let j := algebraMap A B
  have hc (g : GroupPoints d K) : IsUnit (orbitPoint d s t O a g c) := by
    change IsUnit (((orbitPoint d s t O a g).comp (algebraMap O A)) π)
    rw [orbitPoint_base,isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ
  obtain ⟨θ,hθ,he⟩ := open_points (orbitPoint d s t O a) (orbitPoint_separates d s t O a) c hc
  let b := j ∘ variableImage d s t O a
  let r := j.comp (algebraMap O A)
  have ha (y : GroupPoints d K) (g : GaugeIndex d → K) (hg : IsGauge d g) :
      eval₂Hom ((θ y).comp r) (transformed d s t (θ y ∘ b) g) P = 0 := by
    have hθ' : (θ y).comp j = orbitPoint d s t O a y := he y
    rw [show (θ y).comp r = algebraMap O K by unfold r; rw [← RingHom.comp_assoc,hθ',orbitPoint_base],
      show θ y ∘ b = transformed d s t a y.val from
        (congrArg (fun f : A →+* K => f ∘ variableImage d s t O a) hθ').trans
          (orbitPoint_variables d s t O a y),
      transformed_compose]
    exact (mem_ideal_iff d s t O a (RingHom.id K) P).mp hP _ (compose_ok d hg y.property)
  let f : B →+* D := IsLocalization.Away.lift c hu
  have hf : f.comp j = φ := IsLocalization.Away.lift_comp c hu
  have h := moved_zero d s t θ hθ r b P ha f ψ
  have h₁ : f.comp r = φ.comp (algebraMap O A) := by
    change f.comp (j.comp (algebraMap O A)) = _
    rw [← RingHom.comp_assoc,hf]
  have h₂ : f ∘ b = φ ∘ variableImage d s t O a :=
    congrArg (fun F : A →+* D => F ∘ variableImage d s t O a) hf
  rwa [h₁,h₂] at h

variable [IsDiscreteValuationRing O]

/-- Evaluation of the coaction after restricting the second factor to Z. -/
def coaction : MvPolynomial (Coefficient d s t) O →+* productRing d s t O a :=
  let φ : model d s t O a →+* productRing d s t O a := Algebra.TensorProduct.includeRight.toRingHom
  let ψ : Coord d O →+* productRing d s t O a := Algebra.TensorProduct.includeLeftRingHom
  moved d s t (φ.comp (algebraMap O (model d s t O a)))
    (φ ∘ variableImage d s t O a) (ψ ∘ entries d O)

/-- The defining ideal of the closure is stable as a scheme. -/
theorem stable :
    RingHom.ker (restriction d s t O a).toRingHom ≤ RingHom.ker (coaction d s t O a) := by
  intro P hP
  let T := productRing d s t O a
  let φ : model d s t O a →+* T := Algebra.TensorProduct.includeRight.toRingHom
  let ψ : Coord d O →+* T := Algebra.TensorProduct.includeLeftRingHom
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let c := algebraMap O T π
  let f := algebraMap T (Localization.Away c)
  have ht : Module.IsTorsionFree O T := product_torsion_free d s t O a
  have hi : Function.Injective f := away_injective hπ.ne_zero
  have he : φ (algebraMap O (model d s t O a) π) = c :=
    Algebra.TensorProduct.includeRight.commutes π
  have hu : IsUnit ((f.comp φ) (algebraMap O (model d s t O a) π)) := by
    rw [RingHom.comp_apply,he]
    exact IsLocalization.Away.algebraMap_isUnit c
  change moved d s t (φ.comp _) (φ ∘ variableImage d s t O a) (ψ ∘ entries d O) P = 0
  apply hi
  rw [moved_map,map_zero]
  exact stable_generic d s t O a π hπ.ne_zero P hP (f.comp φ) (f.comp ψ) hu

end LeanK6.IntegralTensors.Orbit.Split
