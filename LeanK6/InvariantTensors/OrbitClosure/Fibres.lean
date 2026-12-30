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

public import LeanK6.InvariantTensors.OrbitClosure.Open
public import LeanK6.InvariantTensors.OrbitClosure.Gauge
public import LeanK6.InvariantTensors.OrbitClosure.Dimension

/-! # The dimension of a possible boundary orbit (§5.4) -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors.Orbit Split MvPolynomial

variable {I J k : Type*} [Field k] [IsAlgClosed k] [Fintype I] [Finite J]
    (d : I → ℕ) (s t : J → List I) (x y : Coefficient d s t → k)

omit [Finite J] [IsAlgClosed k] in
theorem finite_values (h : (relative d s t x y).Finite)
    (g : GaugeIndex d → k) (hg : IsGauge d g) (z : model d s t k x) :
    Set.Finite {v | ∃ ψ : Coord d k →+* k,
        ψ.comp (algebraMap (model d s t k y) (Coord d k)) =
          (point d (RingHom.id k) g hg).comp (algebraMap (model d s t k y) (Coord d k)) ∧
        ψ z = v} := by
  obtain ⟨P,hP⟩ := z.property
  change restriction d s t k x P = (z : Coord d k) at hP
  apply ((finite_over_orbit d s t x y h g hg).image (fun u => eval u P)).subset
  rintro _ ⟨ψ,hψ,rfl⟩
  have he : ψ.comp (inc d k) = RingHom.id k := by
    apply RingHom.ext
    intro a
    exact (DFunLike.congr_fun hψ (algebraMap k (model d s t k y) a)).trans
      (point_inc d _ g hg a)
  have hw := specializing d ψ
  have ht (a : Coefficient d s t → k) :
      ψ ∘ tuple d s t a = transformed d s t a (ψ ∘ entries d k) := by
    rw [map_tuple,he]
    rfl
  refine ⟨_,⟨_,hw,?_,rfl⟩,?_⟩
  · rw [← ht]
    exact (show ψ ∘ tuple d s t y = point d (RingHom.id k) g hg ∘ tuple d s t y from
      funext fun i => DFunLike.congr_fun hψ (variableImage d s t k y i)).trans
        (point_tuple d s t y (RingHom.id k) g hg)
  · rw [← hP,restriction,aeval_eq_eval₂Hom,Split.eval_comp,ht,← inc_eq,he]
    rfl

/-- The simultaneous orbit projects dominantly to each factor. Over
the second factor each fibre is finite, using the finite stabilizer
quotient. This gives the dimension inequality reverse to inclusion. -/
theorem orbit_dim_le (h : (relative d s t x y).Finite) :
    Algebra.trdeg k (model d s t k x) ≤ Algebra.trdeg k (model d s t k y) := by
  let Y := model d s t k y
  let D := Coord d k
  have hD : IsDomain D := domain d k
  have hA : Algebra.FiniteType k D := coord_finite d k
  have hY : Algebra.FiniteType k Y := model_finite d s t k y
  have hN := Algebra.FiniteType.isNoetherianRing k Y
  have hft : Algebra.FiniteType Y D := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  apply dim_le
  intro z
  apply algebraic_of_finite (k := k)
  intro a ha
  obtain ⟨g,hg,hu⟩ : ∃ g, ∃ hg : IsGauge d g, point d (RingHom.id k) g hg a ≠ 0 := by
    by_contra! he
    exact ha (Subtype.ext (generic_fiber_zero d (RingHom.id k) (a : D) he))
  exact ⟨(point d (RingHom.id k) g hg).comp (algebraMap Y D),hu,
    finite_values d s t x y h g hg z⟩

end LeanK6.Closure
