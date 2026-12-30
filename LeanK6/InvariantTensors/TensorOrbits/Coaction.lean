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

public import LeanK6.InvariantTensors.TensorOrbits.Model
public import LeanK6.InvariantTensors.TensorOrbits.BaseChange

/-! # Testing equations of a mixed tensor action on a generic fibre -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial

variable {I J : Type*} (d : I → ℕ) (s t : J → List I)
    {O A D U E T : Type*} [CommRing O] [CommRing A] [CommRing D] [CommRing U]
    [Field E] [Infinite E]

def moved (r : O →+* D) (x : Coefficient d s t → D) (g : GaugeIndex d → D) :
    MvPolynomial (Coefficient d s t) O →+* D := eval₂Hom r (mixed d s t x g)

theorem moved_map (f : D →+* U) (r : O →+* D) (x : Coefficient d s t → D)
    (g : GaugeIndex d → D) (P : MvPolynomial (Coefficient d s t) O) :
    f (moved d s t r x g P) = moved d s t (f.comp r) (f ∘ x) (f ∘ g) P := by
  rw [moved,moved,← mixed_map]
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply]
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X P i hp => rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X']; rfl

variable [Fintype I]

theorem moved_zero (θ : T → A →+* E) (hθ : ∀ z, (∀ y, θ y z = 0) → z = 0)
    (r : O →+* A) (x : Coefficient d s t → A) (P : MvPolynomial (Coefficient d s t) O)
    (hp : ∀ y g, IsGauge d g →
      eval₂Hom ((θ y).comp r) (transformed d s t (θ y ∘ x) g) P = 0)
    (φ : A →+* D) (ψ : Coord d O →+* D) :
    moved d s t (φ.comp r) (φ ∘ x) (ψ ∘ entries d O) P = 0 := by
  have h : moved d s t ((inc d A).comp r) (inc d A ∘ x) (entries d A) P = 0 := by
    apply coord_zero d θ hθ
    intro y g hg
    have hinc : (point d (θ y) g hg).comp (inc d A) = θ y :=
      RingHom.ext (point_inc d (θ y) g hg)
    rw [moved_map,← RingHom.comp_assoc,hinc,point_entries,← Function.comp_assoc,
      ← RingHom.coe_comp,hinc]
    exact hp y g hg
  have hz := congrArg (changeBase d φ ψ) h
  rw [map_zero,moved_map,← RingHom.comp_assoc,changeBase_inc,changeBase_entries,
    ← Function.comp_assoc,← RingHom.coe_comp,changeBase_inc] at hz
  exact hz

/- Extend a separating family of points to a principal open containing them. -/
omit [Infinite E] in
theorem open_points (θ : T → A →+* E) (hθ : ∀ z, (∀ y, θ y z = 0) → z = 0)
    (c : A) (hc : ∀ y, IsUnit (θ y c)) :
    ∃ θ' : T → Localization.Away c →+* E,
      (∀ z, (∀ y, θ' y z = 0) → z = 0) ∧
      ∀ y, (θ' y).comp (algebraMap A (Localization.Away c)) = θ y := by
  let θ' : T → Localization.Away c →+* E := fun y =>
    IsLocalization.Away.lift c (hc y)
  refine ⟨θ', ?_, fun y => IsLocalization.Away.lift_comp c (hc y)⟩
  intro z hz
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj c z
  have h0 : a = 0 := by
    apply hθ
    intro y
    rw [show θ y a = θ' y (algebraMap A _ a) from
      (IsLocalization.Away.lift_eq c (hc y) a).symm,← ha,map_mul,hz y,zero_mul]
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away c) c n).mul_left_inj.mp
  rw [ha,h0,map_zero,zero_mul]

end LeanK6.IntegralTensors.Orbit.Split
