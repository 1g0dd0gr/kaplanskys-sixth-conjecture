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

public import LeanK6.Rigidity.Cohomology.Sphere.Transversals
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open SNC

namespace BaseChange

open Polynomial

def pullback (m : ℕ) : ℂ[X] →+* ℂ[X] := (expand ℂ m).toRingHom

theorem finite (m : ℕ) (hm : 0 < m) : (pullback m).Finite := by
  let : Module ℂ[X] ℂ[X] := (pullback m).toAlgebra.toModule
  let s : Set ℂ[X] := (fun k : ℕ => X ^ k) '' Set.Iio m
  change Module.Finite ℂ[X] ℂ[X]
  rw [Module.finite_def,Submodule.fg_def]
  refine ⟨s,(Set.finite_Iio m).image _,Submodule.eq_top_iff'.mpr ?_⟩
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | monomial n a =>
    have h₀ : (X ^ (n%m) : ℂ[X]) ∈ Submodule.span ℂ[X] s :=
      Submodule.subset_span ⟨n%m,Nat.mod_lt n hm,rfl⟩
    have h := Submodule.smul_mem _ (C a * X ^ (n/m)) h₀
    change expand ℂ m (C a * X ^ (n/m)) * X ^ (n%m) ∈ Submodule.span ℂ[X] s at h
    rwa [map_mul, map_pow, expand_C, expand_X, mul_assoc, ← pow_mul,
      ← pow_add, Nat.div_add_mod, C_mul_X_pow_eq_monomial] at h

theorem positive {m : ℕ} (h : (pullback m).Finite) : 0 < m := by
  by_contra! hn
  have e : m = 0 := Nat.eq_zero_of_le_zero hn
  have hc : pullback m = (algebraMap ℂ ℂ[X]).comp (evalRingHom 1) := by
    apply RingHom.ext
    intro f
    rw [e]
    exact (expand_zero f).trans (C_eq_algebraMap _)
  rw [hc] at h
  exact Polynomial.not_finite (R := ℂ)
    (RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite h))

theorem evaluate (m : ℕ) (f : ℂ[X]) (t : ℂ) :
    eval t (pullback m f) = eval (t^m) f := by
  change eval t (f.comp (X ^ m)) = _
  rw [eval_comp, eval_pow, eval_X]

theorem restrict (m : ℕ) [NeZero m] {b : Bool} (t : Piece b) :
    eval t.val (pullback m X) = (power m b t).val := by
  rw [evaluate, eval_X]
  rfl

def map (m : ℕ) (h : (pullback m).Finite) (b : Bool) : C(Piece b, Piece b) := by
  let : NeZero m := ⟨(positive h).ne'⟩
  refine ⟨fun t => ⟨eval t.val (pullback m X),?_⟩,?_⟩
  · rw [restrict]
    exact (power m b t).property
  · apply Continuous.subtype_mk
    simp only [evaluate, eval_X]
    exact continuous_subtypeVal.pow m

theorem map_eq (m : ℕ) (h : (pullback m).Finite) [NeZero m] (b : Bool) (t : Piece b) :
    map m h b t = power m b t := Subtype.ext (restrict m t)

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (f : CoverArc p h)

theorem lift :
    ∃ m : ℕ, ∃ hf : (pullback m).Finite, ∃ g : UpArc p h,
      ∀ t, sphereProject p h (g t) = f (map m hf true t) := by
  obtain ⟨m,hm,g,l⟩ := lift_arc p h f
  let : NeZero m := ⟨hm.ne'⟩
  exact ⟨m,finite m hm,g,fun t => (l t).trans (congrArg f (map_eq _ _ _ _).symm)⟩

theorem over {m : ℕ} {hf : (pullback m).Finite} [NeZero m] {g : UpArc p h}
    (e : ∀ t, sphereProject p h (g t) = f (map m hf true t)) :
    ∀ t, sphereProject p h (g t) = f (power m true t) := by
  intro t
  rw [e, map_eq]

end BaseChange

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
