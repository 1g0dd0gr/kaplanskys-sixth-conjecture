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

public import LeanK6.InvariantTensors.IntegralOrbits.Polar
public import LeanK6.InvariantTensors.TensorOrbits.Constant
public import LeanK6.InvariantTensors.InvariantProjection.Defined

/-!
# Lemma 5.3, the schematic orbit closure and power lifting (p. 21)

The equality in `SchemeFixed` lives in the coordinate ring of the split group over the
*ambient polynomial ring*. The output of power lifting is such a polynomial over the
original DVR, and its image in the coordinate ring of the closure is the prescribed
power. The proof uses the determinant projections defined in
`LeanK6.InvariantProjection`.
-/

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.OrbitClosure
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.IntegralTensors.Orbit.Split LeanK6.GroundField MvPolynomial

variable {I J : Type*} [Fintype I] (d : I → ℕ) (s t : J → List I)

section Scheme
variable {O : Type*} [CommRing O]

/-- The universal mixed substitution in `O[V][G]` fixes the polynomial. -/
def SchemeFixed (P : MvPolynomial (Coefficient d s t) O) : Prop :=
  let A := MvPolynomial (Coefficient d s t) O
  moved d s t ((inc d A).comp C) (inc d A ∘ X) (entries d A) P = inc d A P

/-- The polynomial identity holds over the integral model once it holds on
the points of an infinite field containing the coefficient ring. -/
theorem schemeFixed_of_values {E : Type*} [Field E] [Infinite E]
    (ρ : O →+* E) (hinj : Function.Injective ρ)
    (P : MvPolynomial (Coefficient d s t) O)
    (h : ∀ x g, IsGauge d g →
      eval₂Hom ρ (transformed d s t x g) P = eval₂Hom ρ x P) :
    SchemeFixed d s t P := by
  let A := MvPolynomial (Coefficient d s t) O
  let θ (x : Coefficient d s t → E) : A →+* E := eval₂Hom ρ x
  have sep : ∀ z, (∀ y, θ y z = 0) → z = 0 := by
    intro z hz
    apply MvPolynomial.map_injective ρ hinj
    rw [map_zero]
    apply MvPolynomial.funext
    intro x
    rw [eval_map,map_zero]
    exact hz x
  apply coord_ext d θ sep
  intro x g hg
  have hinc : (point d (θ x) g hg).comp (inc d A) = θ x :=
    RingHom.ext (point_inc d (θ x) g hg)
  have hc : (θ x).comp C = ρ := RingHom.ext fun r => eval₂Hom_C _ _ _
  have hx : θ x ∘ X = x := funext fun i => eval₂Hom_X' _ _ _
  rw [moved_map,← RingHom.comp_assoc,hinc,hc,point_entries,← Function.comp_assoc,
    ← RingHom.coe_comp,hinc,hx,point_inc]
  exact h x g hg

/-- Specialization to a point and a group element over any commutative ring. -/
theorem SchemeFixed.specialize {R : Type*} [CommRing R] (ρ : O →+* R)
    (P : MvPolynomial (Coefficient d s t) O) (h : SchemeFixed d s t P)
    (x : Coefficient d s t → R) (ψ : Coord d O →+* R) :
    moved d s t ρ x (ψ ∘ entries d O) P = eval₂Hom ρ x P := by
  let φ := eval₂Hom ρ x
  have hc : φ.comp C = ρ := RingHom.ext fun r => eval₂Hom_C _ _ _
  have hx : φ ∘ X = x := funext fun i => eval₂Hom_X' _ _ _
  have he := congrArg (changeBase d φ ψ) h
  rw [moved_map,← RingHom.comp_assoc,changeBase_inc,changeBase_entries,
    ← Function.comp_assoc,← RingHom.coe_comp,changeBase_inc,hc,hx,
    ← RingHom.comp_apply,changeBase_inc] at he
  exact he
end Scheme

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (Padic p) K]
    (ι : K →ₐ[Padic p] PadicAlgCl p) (a : Coefficient d s t → K)

/-- An ambient polynomial fixed over the DVR specializes to an integral
polynomial fixed under the integral gauges of the algebraic closure. -/
theorem fixed_over_closure (P : MvPolynomial (Coefficient d s t) (baseRing ι))
    (h : SchemeFixed d s t P) :
    Fixed (action p d s t) (MvPolynomial.map (into_integers ι) P) := by
  let ρ := ι.toRingHom.comp (algebraMap (baseRing ι) K)
  apply fixed_of_values
  intro x g hg
  have he := SchemeFixed.specialize d s t ρ P h x (point d ρ g hg)
  rw [point_entries] at he
  rw [atTuple,atTuple,eval₂Hom_map_hom,eval₂Hom_map_hom]
  exact he

/-- Power reductivity for the quotient by the ideal of the orbit closure. The class is
arbitrary, subject only to invariance under the descended coaction.
Characteristic-zero density identifies it on the generic orbit with a scalar in `K`.
The integral projection lifts a power of that scalar. Density again identifies the
restriction in `O[Z]`. -/
theorem power_reductive_quotient [Infinite K] [IsDiscreteValuationRing (baseRing ι)]
    (z : model d s t (baseRing ι) a)
    (hz : quotient_coaction d s t (baseRing ι) a z =
      Algebra.TensorProduct.includeRight z) :
    ∃ (m : ℕ) (Q : MvPolynomial (Coefficient d s t) (baseRing ι)),
      0 < m ∧ SchemeFixed d s t Q ∧
      (restriction d s t (baseRing ι) a).rangeRestrict Q = z^m := by
  obtain ⟨P,rfl⟩ := (restriction d s t (baseRing ι) a).rangeRestrict_surjective z
  rw [quotient_coaction_apply] at hz
  let c := eval₂Hom (algebraMap (baseRing ι) K) a P
  let ρ := ι.toRingHom.comp (algebraMap (baseRing ι) K)
  have hp (g) (hg : IsGauge d g) :
      eval₂Hom ρ (transformed d s t (ι ∘ a) g) P = ι c := by
    have he := evaluate_invariant d s t (baseRing ι) a ι.toRingHom P hz g hg
    rw [restriction_point,transformed_id,← Split.eval_comp] at he
    exact he
  obtain ⟨m,Q,hm,hQ,hc⟩ := power_lift_base ι d s t a P c hp
  have hinj : Function.Injective ρ :=
    ι.injective.comp (IsFractionRing.injective (baseRing ι) K)
  refine ⟨m,Q,hm,schemeFixed_of_values d s t ρ hinj Q hQ,?_⟩
  apply Subtype.ext
  change restriction d s t (baseRing ι) a Q = (restriction d s t (baseRing ι) a P)^m
  apply sub_eq_zero.mp
  apply generic_fiber_zero d ι.toRingHom
  intro g hg
  rw [map_sub,map_pow,restriction_point,restriction_point]
  exact sub_eq_zero.mpr ((hc g hg).trans (congrArg (· ^ m) (hp g hg)).symm)

variable [Fintype J]

/-- Under the contraction hypothesis the value at the identity of any invariant
regular function on the orbit closure is integral. Here the value of its lifted
power is evaluated using the equality in the quotient ring. -/
theorem integral_on_closure [Infinite K] [IsDiscreteValuationRing (baseRing ι)]
    (h : Diagrams d s t p (ι ∘ a))
    (z : model d s t (baseRing ι) a)
    (hz : quotient_coaction d s t (baseRing ι) a z =
      Algebra.TensorProduct.includeRight z) :
    point d ι.toRingHom _ (identity_ok d) z.val ∈ integers p := by
  obtain ⟨m,Q,hm,hQ,hres⟩ := power_reductive_quotient d s t ι a z hz
  have hi := all_invariants d s t ι (ι ∘ a) h Q (fixed_over_closure d s t ι Q hQ)
  let v := (point d ι.toRingHom _ (identity_ok d)).comp
    (model d s t (baseRing ι) a).val.toRingHom
  have hv : atTuple p (ι ∘ a) (MvPolynomial.map (into_integers ι) Q) = v z ^ m := by
    rw [← map_pow,← hres,atTuple,eval₂Hom_map_hom]
    change _ = point d ι.toRingHom _ (identity_ok d) (restriction d s t (baseRing ι) a Q)
    rw [restriction_point,transformed_id]
    rfl
  rw [hv] at hi
  change v z ∈ integers p
  rw [integral_iff,local_iff]
  by_cases h0 : v z = 0
  · exact Or.inl h0
  have hvz := hi.resolve_left (pow_ne_zero m h0)
  rw [(finiteValue_normalized p).pow h0] at hvz
  exact Or.inr (nonneg_of_mul_nonneg_right hvz (Nat.cast_pos.mpr hm))

variable [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K]
    [FiniteDimensional (Padic p) K]

/-- If the uniformizer were invertible on the closure, its inverse would be
an invariant there. Its value at the identity cannot be integral. -/
theorem uniformizer_nonunit (h : Diagrams d s t p (ι ∘ a))
    (π : baseRing ι) (hπ : Irreducible π) :
    ¬ IsUnit (algebraMap (baseRing ι) (model d s t (baseRing ι) a) π) := by
  intro hu
  have hD := base_dvr ι
  have hK : Infinite K := Infinite.of_injective (algebraMap (Padic p) K)
    (algebraMap (Padic p) K).injective
  obtain ⟨P,hinv,hfix⟩ := inverse_invariant d s t (baseRing ι) a π hu
  rw [← quotient_coaction_apply] at hfix
  let v := (point d ι.toRingHom _ (identity_ok d)).comp
    (model d s t (baseRing ι) a).val.toRingHom
  have he := congrArg v hinv
  rw [map_mul,map_one,show v (algebraMap (baseRing ι) (model d s t (baseRing ι) a) π) =
    ι (π : K) from point_inc d ι.toRingHom _ (identity_ok d) (π : K)] at he
  apply inverse_outside ι hπ.ne_zero hπ.not_isUnit
  rw [← eq_inv_of_mul_eq_one_right he]
  exact integral_on_closure d s t ι a h _ hfix

end LeanK6.Divisibility.OrbitClosure
