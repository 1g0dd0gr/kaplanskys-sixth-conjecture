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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Cover
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

open Polynomial

variable {K U V W : Type} [Field K] [CommRing U] [CommRing V] [CommRing W]
    [Algebra K U] [Algebra K V] [Algebra K W]

def LineChart (x : U) (f : K[X]) : Prop :=
  letI := (aeval (R:=K) x).toRingHom.toAlgebra
  IsLocalization.Away f U

def LineCover (l : U →ₐ[K] W) (r : V →ₐ[K] W) : Prop :=
  ∃ (x : U) (y : V) (f g : K[X]),
    f.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧ IsCoprime f g.reverse ∧
    l x * r y = 1 ∧ LineChart x f ∧ LineChart y g ∧
    LineChart (l x) (X * f * g.reverse)

namespace LineChart
variable {x : U} {f : K[X]}

theorem unit (h : LineChart x f) : IsUnit (aeval x f) := by
  let := (aeval (R:=K) x).toRingHom.toAlgebra
  have : IsLocalization.Away f U := h
  exact IsLocalization.Away.algebraMap_isUnit (S:=U) f

theorem clear (h : LineChart x f) (u : U) :
    ∃ (n : ℕ) (p : K[X]), u * aeval x f ^ n = aeval x p := by
  let := (aeval (R:=K) x).toRingHom.toAlgebra
  have : IsLocalization.Away f U := h
  exact IsLocalization.Away.surj f u

theorem fraction (h : LineChart x f) (n : ℕ) (p : K[X]) :
    ∃ u : U, u * aeval x f ^ n = aeval x p := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp (h.unit.pow n)
  exact ⟨aeval x p * z,by rw [mul_assoc,hz,mul_one]⟩

theorem injective (h : LineChart x f) (hf : f ≠ 0) : Function.Injective (aeval (R:=K) x) := by
  let := (aeval (R:=K) x).toRingHom.toAlgebra
  have : IsLocalization.Away f U := h
  exact IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

theorem image (l : U →ₐ[K] W) {u : U} {n : ℕ} {p : K[X]}
    (e : u * aeval x f ^ n = aeval x p) :
    l u * aeval (l x) f ^ n = aeval (l x) p := by
  rw [aeval_algHom_apply,aeval_algHom_apply,← map_pow,← map_mul,e]

theorem image_unit (h : LineChart x f) (l : U →ₐ[K] W) : IsUnit (aeval (l x) f) := by
  rw [aeval_algHom_apply]
  exact h.unit.map l

theorem map_injective (h : LineChart x f) (l : U →ₐ[K] W)
    (e : Function.Injective (aeval (R:=K) (l x))) : Function.Injective l := by
  apply (injective_iff_map_eq_zero l).mpr
  intro u hu
  obtain ⟨n,p,hp⟩ := h.clear u
  have a := image l hp
  rw [hu,zero_mul] at a
  have b : p = 0 := e (a.symm.trans (map_zero _).symm)
  rw [b,map_zero] at hp
  exact (h.unit.pow n).mul_left_inj.mp (hp.trans (zero_mul _).symm)

end LineChart

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
