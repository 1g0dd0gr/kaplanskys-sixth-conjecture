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

public import LeanK6.LinkInvariants.Limits.Taper

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Regularization

variable {A : I → ℝ} {X : I → ℝ}

theorem shoulder_tends (p : Tendsto A l (𝓝 a)) (q : Tendsto X l (𝓝 x))
    (h : ∀ᶠ i in l, 0 ≤ A i) : Tendsto (fun i => shoulder (A i) (X i)) l (𝓝 (shoulder a x)) := by
  by_cases e : a = 0
  · subst a
    rw [shoulder_zero]
    exact shoulder_limit p h q
  have c : Continuous posSq := by unfold posSq; fun_prop
  have u := (((c.tendsto _).comp (q.add p)).sub ((c.tendsto _).comp (q.sub p))).div
    (p.const_mul 4) (by exact mul_ne_zero (by norm_num) e)
  rw [shoulder,ite_eq_right e]
  apply u.congr'
  filter_upwards [p.eventually_ne e] with i r
  rw [shoulder,ite_eq_right r]
  rfl

theorem phase_tends (p : Tendsto A l (𝓝 a)) (q : Tendsto X l (𝓝 x)) (h : 0 < a) :
    Tendsto (fun i => phase (A i) (X i)) l (𝓝 (phase a x)) :=
  (((q.add p).max tendsto_const_nhds).sub ((q.sub p).max tendsto_const_nhds)).div
    (p.const_mul _) (by positivity)

variable {T : I → ℝ}

theorem curve_tends (v : Fin n → E3) (h : a ∈ Icc (0 : ℝ) (1/4))
    (p : Tendsto A l (𝓝 a)) (q : Tendsto T l (𝓝 t))
    (r : ∀ᶠ i in l, A i ∈ Icc (0 : ℝ) (1/4)) :
    Tendsto (fun i => curve v (A i) (T i)) l (𝓝 (curve v a t)) := by
  let j := center n t
  have m : |(n:ℝ)*t-j| < 3/4 := lt_of_le_of_lt (offset_bound n t) (by norm_num)
  have z := (q.const_mul (n:ℝ)).sub_const (j:ℝ)
  have y := shoulder_tends p z (r.mono fun _ e => e.1)
  rw [curve_chart v h j m.le]
  have b : Tendsto (fun i => patch v (A i) (vertexIndex n j) (n*T i-j)) l
      (𝓝 (patch v a (vertexIndex n j) (n*t-j))) :=
    (tendsto_const_nhds.add (z.smul tendsto_const_nhds)).add (y.smul tendsto_const_nhds)
  apply b.congr'
  filter_upwards [r,z.abs.eventually (Iio_mem_nhds m)] with i e k
  exact (curve_chart v e j (le_of_lt k)).symm

theorem derivative_tends (v : Fin n → E3) (h : Width a)
    (p : Tendsto A l (𝓝 a)) (q : Tendsto T l (𝓝 t)) (r : ∀ᶠ i in l, Width (A i)) :
    Tendsto (fun i => deriv (curve v (A i)) (T i)) l (𝓝 (deriv (curve v a) t)) := by
  let j := center n t
  have m : |(n:ℝ)*t-j| < 3/4 := lt_of_le_of_lt (offset_bound n t) (by norm_num)
  have z := (q.const_mul (n:ℝ)).sub_const (j:ℝ)
  have y := phase_tends p z h.1
  rw [curve_deriv_at _ h j m]
  have b : Continuous (blend (velocity v (vertexIndex n j - 1)) (velocity v (vertexIndex n j))) :=
    by unfold blend; fun_prop
  apply ((b.tendsto _).comp y).congr'
  filter_upwards [r,z.abs.eventually (Iio_mem_nhds m)] with i e k
  exact (curve_deriv_at v e j k).symm

end LeanK6.Divisibility.LinkLimit
end

