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

public import LeanK6.InvariantTensors.InvariantProjection.Representation

/-!
# Lifting scalar classes on the orbit closure (§5.3)

This is the scalar case of the power lifting theorem needed in the
paper, proved here by the determinant projection. The construction
works over the chosen ring of definition inside the algebraic closure. For an
integral scalar the constant polynomial is a lift. For a nonintegral
scalar the rescaled high power has integral coefficients and we can
take exponent one at the end of the construction.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.InvariantProjection MvPolynomial

variable {I J : Type*} (p : ℕ) [Fact p.Prime] (d : I → ℕ) (s t : J → List I)
    (a : Coefficient d s t → PadicAlgCl p)

theorem fixed_of_values (P : Ambient p (Coefficient d s t))
    (h : ∀ x g, IsGauge d g → atTuple p (transformed d s t x g) P = atTuple p x P) :
    Fixed (action p d s t) P := by
  intro g
  apply MvPolynomial.map_injective (integers p).subtype (fun _ _ e => Subtype.ext e)
  apply MvPolynomial.funext
  intro x
  rw [eval_map,eval_map]
  exact (action_evaluation p d s t g x P).trans (h x g.val g.property.1)

theorem partial_average [DecidableEq I] {O : Type*} [CommRing O] (ρ : O →+* PadicAlgCl p)
    (P : MvPolynomial (Coefficient d s t) O) (c : PadicAlgCl p) (hc : c ∉ integers p) (hρ : Clears ρ c)
    (hP : ∀ g, IsGauge d g → eval₂Hom ρ (transformed d s t a g) P = c)
    (S : Finset I) :
    ∃ Q : MvPolynomial (Coefficient d s t) O,
      (∀ g, IsGauge d g → eval₂Hom ρ (transformed d s t a g) Q = c) ∧
      ∀ i ∈ S, ∀ g : Mat (d i) (PadicAlgCl p), g.det ≠ 0 → ∀ x,
        eval₂Hom ρ (transformed d s t x (factorGauge d i g)) Q = eval₂Hom ρ x Q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨P,hP,fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i S hi ih =>
    obtain ⟨R,hR,hS⟩ := ih
    obtain ⟨Q,hQ,hT⟩ := average_of_regular ρ c hc hρ _ (regular_representation ρ d s t i R)
    refine ⟨Q,fun g hg => hQ _ ?_,?_⟩
    · intro u hu
      rw [transformed_compose]
      exact hR _ (compose_ok d (factorGauge_ok d i hu) hg)
    intro j hj v hv x
    rcases Finset.mem_insert.mp hj with rfl | hj
    · symm
      apply hT _ _ v hv
      intro u _
      rw [transformed_compose,factorGauge_mul]
    · have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      symm
      apply hT _ _ 1 (by rw [Matrix.det_one]; exact one_ne_zero)
      intro u _
      rw [Matrix.mul_one,transformed_compose,factorGauge_comm d hij,
        ← transformed_compose,hS j hj v hv]


/-- A lift defined over the same coefficient ring O. The matrix groups
used in the tests are taken over the geometric generic field. -/
theorem lift_over_base [Finite I] {O : Type*} [CommRing O] (ρ : O →+* PadicAlgCl p)
    (P : MvPolynomial (Coefficient d s t) O) (c : PadicAlgCl p)
    (hc : c ∉ integers p) (hρ : Clears ρ c)
    (hP : ∀ g, IsGauge d g → eval₂Hom ρ (transformed d s t a g) P = c) :
    ∃ Q : MvPolynomial (Coefficient d s t) O,
      (∀ x g, IsGauge d g → eval₂Hom ρ (transformed d s t x g) Q = eval₂Hom ρ x Q) ∧
      ∀ g, IsGauge d g → eval₂Hom ρ (transformed d s t a g) Q = c := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨Q,hQ,hS⟩ := partial_average p d s t a ρ P c hc hρ hP Finset.univ
  refine ⟨Q,?_,hQ⟩
  exact fixed_of_factors d s t (fun x => eval₂Hom ρ x Q) (fun i => hS i (Finset.mem_univ i))

theorem lift_constant [Finite I] (P : Ambient p (Coefficient d s t)) (c : PadicAlgCl p)
    (hP : ∀ g, IsGauge d g → atTuple p (transformed d s t a g) P = c) :
    ∃ Q : Ambient p (Coefficient d s t),
      Fixed (action p d s t) Q ∧ ∀ g, IsGauge d g → atTuple p (transformed d s t a g) Q = c := by
  classical
  by_cases hc : c ∈ integers p
  · refine ⟨C ⟨c,hc⟩,fun g => ?_,fun g _ => ?_⟩
    · rw [action,eval₂Hom_C]
    · simp [atTuple]
  obtain ⟨Q,hQ,he⟩ := lift_over_base p d s t a (integers p).subtype P c hc
    (clears_closure c hc) hP
  exact ⟨Q,fixed_of_values p d s t Q hQ,he⟩

/-- The positive power lift used for the invariant inverse of the uniformizer. -/
theorem scalarLift [Finite I] : ScalarLift p d s t a := by
  intro P c hP
  obtain ⟨Q,hQ,he⟩ := lift_constant p d s t a P c hP
  refine ⟨1,Q,one_pos,hQ,?_⟩
  specialize he (identity d _) (identity_ok d)
  rw [transformed_id] at he
  rw [pow_one,he]

end LeanK6.IntegralTensors.Orbit
