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

public import LeanK6.InvariantTensors.OrbitClosure.Equations
public import LeanK6.InvariantTensors.OrbitClosure.Fibres

/-! # There is no proper boundary orbit (§5.4) -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors.Orbit Split MvPolynomial

variable {I J k : Type*} [Field k] [IsAlgClosed k] [Fintype I] [Finite J]
    (d : I → ℕ) (s t : J → List I) (x y : Coefficient d s t → k)

omit [IsAlgClosed k] [Finite J] in
theorem orbit_ft : (algebraMap (model d s t k x) (Coord d k)).FiniteType := by
  have ht := coord_finite d k
  exact RingHom.finiteType_algebraMap.mpr
    (Algebra.FiniteType.of_restrictScalars_finiteType k _ _)

omit [IsAlgClosed k] [Finite J] in
theorem onto_var [Infinite k] (h : OnClosure d s t x y) (i : Coefficient d s t) :
    onto d s t x y h (variableImage d s t k x i) = variableImage d s t k y i := by
  have hh (a : Coefficient d s t → k) : variableImage d s t k a i =
      (restriction d s t k a).rangeRestrict (X i) :=
    Subtype.ext (aeval_X (R := k) (tuple d s t a) i).symm
  rw [hh,hh,onto_apply]

/-- Orbits with equal dimensions cannot be properly incident. Use the
nonempty open in the image of the first orbit map to see that the two
orbits intersect, then undo the second change of basis. -/
theorem same_orbit (h : OnClosure d s t x y)
    (hi : Function.Injective (onto d s t x y h)) :
    ∃ g, IsGauge d g ∧ transformed d s t x g = y := by
  let A := model d s t k x
  let B := model d s t k y
  let D := Coord d k
  have hD : IsDomain D := domain d k
  have hf : Algebra.FiniteType k A := model_finite d s t k x
  have hN := Algebra.FiniteType.isNoetherianRing k A
  have hAD : Function.Injective (algebraMap A D) := fun _ _ h => Subtype.ext h
  obtain ⟨z,hz,ho⟩ := open_points k (algebraMap A D) hAD (orbit_ft d s t x)
  let f := onto d s t x y h
  have hn : f z ≠ 0 := (map_ne_zero_iff _ hi).mpr hz
  obtain ⟨u,hu,hu'⟩ : ∃ u, ∃ hu : IsGauge d u, point d (RingHom.id k) u hu (f z) ≠ 0 := by
    by_contra! he
    exact hn (Subtype.ext (generic_fiber_zero d (RingHom.id k) (f z : D) he))
  let v := point d (RingHom.id k) u hu
  let ρ := (v.comp (algebraMap B D)).comp f.toRingHom
  obtain ⟨ψ,hψ⟩ := ho ρ hu'
  have he : ψ.comp (inc d k) = RingHom.id k := by
    apply RingHom.ext
    intro c
    have e := DFunLike.congr_fun hψ (algebraMap k A c)
    change ψ (inc d k c) = v (f (algebraMap k A c)) at e
    rw [f.commutes] at e
    exact e.trans (point_inc d _ _ hu c)
  have ht : ψ ∘ tuple d s t x = v ∘ tuple d s t y := by
    funext i
    have e := DFunLike.congr_fun hψ (variableImage d s t k x i)
    change ψ (tuple d s t x i) = v (onto d s t x y h (variableImage d s t k x i)) at e
    rw [onto_var] at e
    exact e
  have hg : transformed d s t x (ψ ∘ entries d k) = transformed d s t y u := by
    rw [map_tuple,he] at ht
    exact ht.trans (point_tuple d s t y (RingHom.id k) u hu)
  exact ⟨_,compose_ok d (flip_ok d hu) (specializing d ψ),
    by rw [← transformed_compose,hg,cancel d s t y hu]⟩

/-- Once the stabilizer in the closure has only finitely many classes
modulo the common scalar gauges, the orbit is closed. -/
theorem closed_orbit (h : OnClosure d s t x y) (hc : (relative d s t x y).Finite) :
    ∃ g, IsGauge d g ∧ transformed d s t x g = y := by
  have hD := domain d k
  have hf := model_finite d s t k x
  apply same_orbit d s t x y h
  exact injective_of_dim _ (onto_surj d s t x y h) (orbit_dim_le d s t x y hc)

end LeanK6.Closure
