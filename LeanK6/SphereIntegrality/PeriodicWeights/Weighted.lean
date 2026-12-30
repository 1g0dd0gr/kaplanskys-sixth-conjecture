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

public import LeanK6.SphereIntegrality.IntegralModels.ApproximateTrace
public import LeanK6.SphereIntegrality.IntegralModels.SeriesNorm
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Matrix IsUltrametricDist

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {ι κ μ β : Type*}

def Weight (c : ℝ) (x : Series K) : Prop :=
  ∀ d, ‖x.coeff d‖ ≤ Real.exp (c-d)

namespace Weight

variable {a b : ℝ} {x y : Series K}

omit [IsUltrametricDist K] in
theorem mono (h : Weight a x) (ab : a ≤ b) : Weight b x :=
  fun d => (h d).trans (Real.exp_le_exp.mpr (by linarith))

omit [IsUltrametricDist K] in
theorem zero (a : ℝ) : Weight a (0 : Series K) := by
  intro d; simp; exact (Real.exp_pos _).le

omit [IsUltrametricDist K] in
theorem single {d : ℝ} {v : K} (h : ‖v‖ ≤ Real.exp (a-d)) :
    Weight a (AddMonoidAlgebra.single d v) := by
  intro t
  by_cases e : d = t
  · subst t; simpa
  · simp [e]; exact (Real.exp_pos _).le

omit [IsUltrametricDist K] in
theorem tilt {h u θ C : ℝ} {v : K} (hv : ‖v‖ ≤ Real.exp (-h))
    (hθ : 0 ≤ θ) (hu : |u| ≤ C) :
    Weight (θ*C) (AddMonoidAlgebra.single (h-θ*u) v) := by
  apply single
  exact hv.trans (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hu).1]))

theorem sum (s : Finset β) {x : β → Series K} (h : ∀ i ∈ s, Weight a (x i)) :
    Weight a (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | insert i s hi ih =>
    intro d
    rw [Finset.sum_insert hi, AddMonoidAlgebra.coeff_add,_root_.add_apply]
    exact (norm_add_le_max _ _).trans (max_le (h i (by simp) d)
      (ih (fun j hj => h _ (by simp [hj])) d))

theorem mul (hx : Weight a x) (hy : Weight b y) : Weight (a+b) (x*y) := by
  intro d
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have nn := (Real.exp_pos (a+b-d)).le
  refine norm_sum_le_of_forall_le_of_nonneg nn fun i _ => ?_
  rw [Finsupp.sum]
  refine norm_sum_le_of_forall_le_of_nonneg nn fun j _ => ?_
  split
  next e =>
    rw [norm_mul, ← e,show a+b-(i+j) = a-i+(b-j) by ring,Real.exp_add]
    exact mul_le_mul (hx i) (hy j) (norm_nonneg _) (Real.exp_pos _).le
  · simpa

end Weight

def MatrixWeight (p : ι → ℝ) (q : κ → ℝ) (c : ℝ) (U : Matrix ι κ (Series K)) : Prop :=
  ∀ i j, Weight (q j - p i + c) (U i j)

namespace MatrixWeight
variable {p : ι → ℝ} {q : κ → ℝ} {r : μ → ℝ} {a b : ℝ}
  {U : Matrix ι κ (Series K)} {V : Matrix κ μ (Series K)}

omit [IsUltrametricDist K] in
theorem mono (h : MatrixWeight p q a U) (ab : a ≤ b) : MatrixWeight p q b U :=
  fun i j => (h i j).mono (by linarith)

theorem mul [Fintype κ] (h : MatrixWeight p q a U) (k : MatrixWeight q r b V) :
    MatrixWeight p r (a+b) (U*V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Weight.sum _ fun u _ => ((h i u).mul (k u j)).mono (by linarith)

theorem trace [Fintype ι] {U : Matrix ι ι (Series K)} (h : MatrixWeight p p a U) :
    Weight a U.trace := by
  exact Weight.sum _ fun i _ => by simpa using h i i

end MatrixWeight

namespace Approximation
variable {Γ α : Type*} [Group Γ] [Group.FG Γ] [Fintype ι] [DecidableEq ι]
  {l : Filter α} [l.NeBot] {A : Γ →* Matrix ι ι K} {t : Set Γ}
  (F : Approximation (Series.detector K) l A t)

theorem bounded_trace (rigid : MatrixRigid A t) (g : Γ)
    (c : α → ℝ) (hc : Tendsto c l (𝓝 0))
    (h : ∀ᶠ i in l, Weight (c i) (F.Y g i).trace) : ‖(A g).trace‖ ≤ 1 := by
  refine F.trace_bound rigid g (Series.atZero K) (fun x => Series.coeff_le x 0)
    Series.atZero_one (fun i => Real.exp (c i)) ?_ ?_
  · simpa using hc.rexp
  · filter_upwards [h] with i hi
    have v := hi 0
    rw [sub_zero] at v
    exact v

theorem tilted_trace (rigid : MatrixRigid A t) (g : Γ)
    (θ : α → ℝ) (hθ : Tendsto θ l (𝓝 0)) (C : ℝ)
    (h : ∀ᶠ i in l, ∃ p : ι → ℝ, MatrixWeight p p (θ i*C) (F.Y g i)) :
    ‖(A g).trace‖ ≤ 1 := by
  refine F.bounded_trace rigid g (fun i => θ i*C) (by simpa using hθ.mul_const C) ?_
  filter_upwards [h] with i hi
  obtain ⟨_,hp⟩ := hi
  exact hp.trace

end Approximation
end SphereIntegrality
end
