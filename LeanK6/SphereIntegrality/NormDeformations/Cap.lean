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
public import LeanK6.SphereIntegrality.NormDeformations.Represent

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {p q r : Fin n → ℝ} {a b : ℝ} {U V W : Sq n (Series K)}

def put (K : Type) [NontriviallyNormedField K] (n : ℕ) :
    Sq n K →+* Sq n (Series K) := (algebraMap K (Series K)).mapMatrix

def value (K : Type) [NontriviallyNormedField K] (n : ℕ) :
    Sq n (Series K) →+* Sq n K := (Series.evaluate K).toRingHom.mapMatrix

omit [IsUltrametricDist K] in
theorem value_put (A : Sq n K) : value K n (put K n A) = A := by
  ext i j
  exact (Series.evaluate K).commutes (A i j)

def Cap (p q : Fin n → ℝ) (a : ℝ) (U : Sq n (Series K)) : Prop :=
  ∀ j l, Series.size (U j l) ≤ Real.exp (q l - p j + a)

namespace Cap
omit [IsUltrametricDist K] in
theorem zero (p q : Fin n → ℝ) (a : ℝ) : Cap p q a (0 : Sq n (Series K)) := by
  intro j l
  rw [Matrix.zero_apply,Series.size_zero]
  exact (Real.exp_pos _).le

omit [IsUltrametricDist K] in
theorem mono (h : Cap p q a U) (ab : a ≤ b) : Cap p q b U :=
  fun j l => (h j l).trans (Real.exp_le_exp.mpr (by linarith))

omit [IsUltrametricDist K] in
theorem neg (h : Cap p q a U) : Cap p q a (-U) := by
  intro j l
  rw [Matrix.neg_apply,Series.size_neg]
  exact h j l

theorem add (h : Cap p q a U) (v : Cap p q a V) : Cap p q a (U+V) := by
  intro j l
  rw [Matrix.add_apply]
  exact (Series.size_add_le _ _).trans (max_le (h j l) (v j l))

theorem sub (h : Cap p q a U) (v : Cap p q a V) : Cap p q a (U-V) := by
  rw [sub_eq_add_neg]; exact h.add v.neg

theorem sum {ι : Type*} (s : Finset ι) {T : ι → Sq n (Series K)}
    (h : ∀ i ∈ s, Cap p q a (T i)) : Cap p q a (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _ _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem sum_le {ι : Type*} (s : Finset ι) {t : ι → Series K}
    (h : ∀ i ∈ s, Series.size (t i) ≤ Real.exp a) :
    Series.size (∑ i ∈ s, t i) ≤ Real.exp a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Series.size_zero]; exact (Real.exp_pos _).le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Series.size_add_le _ _).trans
      (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))

theorem mul (h : Cap p q a U) (v : Cap q r b V) : Cap p r (a+b) (U*V) := by
  intro i j
  rw [Matrix.mul_apply]
  apply sum_le
  intro u _
  rw [Series.size_mul]
  refine (mul_le_mul (h i u) (v u j) (Series.size_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

omit [IsUltrametricDist K] in
theorem constant {A : Sq n K} (h : ∀ j l, ‖A j l‖ ≤ Real.exp (q l-p j+a)) :
    Cap p q a (put K n A) := by
  intro j l
  change Series.size (algebraMap K (Series K) (A j l)) ≤ _
  rw [AddMonoidAlgebra.coe_algebraMap,Function.comp_apply,Series.size_single]
  exact h j l

end Cap

omit [IsUltrametricDist K] in
theorem weight_constant {A : Sq n K} (h : ∀ j l, ‖A j l‖ ≤ Real.exp (q l-p j+a)) :
    MatrixWeight p q a (put K n A) := by
  intro j l
  change Weight _ (algebraMap K (Series K) (A j l))
  rw [AddMonoidAlgebra.coe_algebraMap,Function.comp_apply]
  exact Weight.single (d := 0) (by rw [sub_zero]; exact h j l)

omit [IsUltrametricDist K] in
theorem one_bound (K : Type) [NontriviallyNormedField K] (p : Fin n → ℝ) (j l : Fin n) :
    ‖(1 : Sq n K) j l‖ ≤ Real.exp (p l-p j+0) := by
  by_cases e : j = l
  · subst l; simp
  · rw [Matrix.one_apply_ne e,norm_zero]; exact (Real.exp_pos _).le

def Both (p q : Fin n → ℝ) (θ a : ℝ) (U : Sq n (Series K)) : Prop :=
  Cap p q a U ∧ MatrixWeight p q (θ*a) U

namespace Both
variable {θ : ℝ}

omit [IsUltrametricDist K] in
theorem mono (t : 0 ≤ θ) (h : Both p q θ a U) (ab : a ≤ b) : Both p q θ b U :=
  ⟨h.1.mono ab,h.2.mono (mul_le_mul_of_nonneg_left ab t)⟩

theorem mul (h : Both p q θ a U) (v : Both q r θ b V) : Both p r θ (a+b) (U*V) :=
  ⟨h.1.mul v.1,by rw [mul_add]; exact h.2.mul v.2⟩

omit [IsUltrametricDist K] in
theorem constant {A : Sq n K} (h : ∀ j l, ‖A j l‖ ≤ Real.exp (q l-p j)) :
    Both p q θ 0 (put K n A) :=
  ⟨Cap.constant (by simpa only [add_zero]),weight_constant (by simpa only [mul_zero,add_zero])⟩

omit [IsUltrametricDist K] in
theorem one (p : Fin n → ℝ) : Both p p θ 0 (1 : Sq n (Series K)) := by
  rw [← map_one (put K n)]
  exact constant (by simpa using one_bound K p)

end Both
end Tilt
end SphereIntegrality
end
