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

public import LeanK6.Algebra.FieldTransport
public import LeanK6.InvariantTensors.Contractions.Moments
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Uniform bounds on positive power traces control the individual
eigenvalues under an arbitrary embedding into an algebraic closure of
a p-adic field. The constant can depend on both operator and embedding. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open LeanK6.TracePairing LeanK6.GroundField Module
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)

theorem normalized : NormalizedAt p (finiteValue p ∘ σ) where
  mul x y hx hy := by
    simp only [Function.comp_apply,map_mul]
    exact (finiteValue_normalized p).mul _ _ (map_ne_zero_iff _ σ.injective |>.mpr hx)
      (map_ne_zero_iff _ σ.injective |>.mpr hy)
  nat n hn := by
    simp only [Function.comp_apply,map_natCast]
    exact (finiteValue_normalized p).nat _ hn

theorem nonarch : Nonarch (finiteValue p ∘ σ) := by
  intro c x y hx hy
  simp only [AtLeast, Function.comp_apply] at *
  have h := finiteValue_nonarch p c (σ x) (σ y)
  rw [← map_add] at h
  simpa only [AtLeast,map_eq_zero_iff _ σ.injective] using
    (h (Or.imp_left (fun ex => by rw [ex,map_zero]) hx)
      (Or.imp_left (fun ey => by rw [ey,map_zero]) hy))

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (U : End ℂ V)

theorem bound_eigen (b : ℝ) (h : ∀ m : ℕ, 0 < m →
    ‖σ (LinearMap.trace ℂ V (U^m))‖ ≤ b) (a : ℂ) (ha : U.HasEigenvalue a) :
    ‖σ a‖ ≤ 1 := by
  by_cases hz : a = 0
  · simp [hz]
  have hl : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  have hb : ∀ m : ℕ, 0 < m →
      AtLeast (finiteValue p ∘ σ) (-Real.log b / Real.log p)
        (LinearMap.trace ℂ V (U^m)) := by
    intro m hm
    by_cases h0 : LinearMap.trace ℂ V (U^m) = 0
    · exact Or.inl h0
    exact Or.inr (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (norm_pos_iff.mpr ((map_ne_zero_iff _ σ.injective).mpr h0)) (h m hm))) hl.le)
  have hv := eigenvalue_nonnegative_of_trace_bound (normalized σ) (nonarch σ) U hb ha hz
  by_contra! h1
  exact (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos h1)) hl).not_ge hv

theorem norm_of_integral {x : ℂ} (hx : IsIntegral ℤ x) : ‖σ x‖ ≤ 1 := by
  let v := (PadicAlgCl.valued p).v
  have hx' : IsIntegral v.integer (σ x) :=
    (hx.map σ.toRingHom.toIntAlgHom).tower_top
  have h := (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hx'
  change ((v (σ x) : ℝ≥0) : ℝ) ≤ 1
  exact_mod_cast h

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
