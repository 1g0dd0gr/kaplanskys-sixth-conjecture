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

public import LeanK6.InvariantTensors.TensorOrbits.Quotient

/-! # Evaluation of an invariant scalar class on every orbit point -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial
open scoped TensorProduct

variable {I J : Type*} [Fintype I] (d : I → ℕ) (s t : J → List I)
    {K E : Type*} [Field K] [Field E] (O : Type*) [CommRing O] [Algebra O K]
    (a : Coefficient d s t → K)

theorem evaluate_invariant (ι : K →+* E)
    (P : MvPolynomial (Coefficient d s t) O)
    (hp : coaction d s t O a P =
      Algebra.TensorProduct.includeRight ((restriction d s t O a).rangeRestrict P))
    (g : GaugeIndex d → E) (hg : IsGauge d g) :
    eval₂Hom (ι.comp (algebraMap O K)) (transformed d s t (ι ∘ a) g) P =
      point d ι _ (identity_ok d) (restriction d s t O a P) := by
  let ρ := ι.comp (algebraMap O K)
  let _ := ρ.toAlgebra
  let A := model d s t O a
  let T := productRing d s t O a
  let i : A →ₐ[O] T := Algebra.TensorProduct.includeRight
  let j : Coord d O →ₐ[O] T := Algebra.TensorProduct.includeLeft
  let v : A →ₐ[O] E :=
    { (point d ι _ (identity_ok d)).comp (model d s t O a).val.toRingHom with
      commutes' := fun x => point_inc d ι _ (identity_ok d) (algebraMap O K x) }
  let u : Coord d O →ₐ[O] E :=
    { point d ρ g hg with commutes' := fun x => point_inc d ρ g hg x }
  let F : T →ₐ[O] E := Algebra.TensorProduct.lift u v (fun _ _ => Commute.all _ _)
  have hi : F.comp i = v := Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  have hj : F.comp j = u := Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hR : F.toRingHom.comp (i.toRingHom.comp (algebraMap O A)) = ρ := by
    apply RingHom.ext
    intro r
    exact (AlgHom.congr_fun hi _).trans (v.commutes r)
  have hX : F.toRingHom ∘ (i.toRingHom ∘ variableImage d s t O a) = ι ∘ a := by
    change (F.comp i) ∘ variableImage d s t O a = _
    rw [hi]
    exact (point_tuple d s t a ι _ (identity_ok d)).trans (transformed_id d s t _)
  have hG : F.toRingHom ∘ (j.toRingHom ∘ entries d O) = g := by
    change (F.comp j) ∘ entries d O = _
    rw [hj]
    exact point_entries d ρ g hg
  have h := congrArg F.toRingHom hp
  change F.toRingHom (moved d s t (i.toRingHom.comp (algebraMap O A))
    (i.toRingHom ∘ variableImage d s t O a) (j.toRingHom ∘ entries d O) P) =
      (F.comp i) ((restriction d s t O a).rangeRestrict P) at h
  rw [moved_map,hR,hX,hG,hi] at h
  exact h

variable [Infinite K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

theorem constant_inverse (ι : K →+* E) (π : O)
    (hu : IsUnit (algebraMap O (model d s t O a) π)) :
    ∃ P : MvPolynomial (Coefficient d s t) O, ∀ g, IsGauge d g →
      eval₂Hom (ι.comp (algebraMap O K)) (transformed d s t (ι ∘ a) g) P =
        (ι (algebraMap O K π))⁻¹ := by
  obtain ⟨P,hπ,hP⟩ := inverse_invariant d s t O a π hu
  let v := (point d ι _ (identity_ok d)).comp (model d s t O a).val.toRingHom
  have h := congrArg v hπ
  rw [map_mul,map_one,show v (algebraMap O (model d s t O a) π) = ι (algebraMap O K π)
    from point_inc d ι _ (identity_ok d) (algebraMap O K π)] at h
  exact ⟨P,fun g hg => (evaluate_invariant d s t O a ι P hP g hg).trans (eq_inv_of_mul_eq_one_right h)⟩

end LeanK6.IntegralTensors.Orbit.Split
