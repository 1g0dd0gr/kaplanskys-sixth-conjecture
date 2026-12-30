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

public import LeanK6.SphereIntegrality.IntegralModels.BoundedFamily
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Field.Ultra

@[expose] public section
noncomputable section
namespace SphereIntegrality
open IsUltrametricDist

set_option autoImplicit false
set_option maxHeartbeats 450000

abbrev Series (K : Type*) [NormedField K] := AddMonoidAlgebra K ℝ

namespace Series
variable {K : Type*} [NormedField K]

def size (x : Series K) : ℝ :=
  if h : x.coeff.support.Nonempty then x.coeff.support.sup' h (fun i => ‖x.coeff i‖) else 0

theorem size_attained (x : Series K) : ∃ i, x.size = ‖x.coeff i‖ := by
  by_cases h : x.coeff.support.Nonempty
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' h (fun i => ‖x.coeff i‖)
    exact ⟨i,by rw [size,dite_eq_left h,hi]⟩
  · have z := Finset.not_nonempty_iff_eq_empty.mp h
    have hx : x.coeff = 0 := Finsupp.support_eq_empty.mp z
    exact ⟨0, by simp [size,hx]⟩

theorem size_nonneg (x : Series K) : 0 ≤ x.size := by
  obtain ⟨i,h⟩ := x.size_attained
  rw [h]; exact norm_nonneg _

theorem coeff_le (x : Series K) (i : ℝ) : ‖x.coeff i‖ ≤ x.size := by
  by_cases h : x.coeff i = 0
  · simpa only [h,norm_zero] using x.size_nonneg
  · have hi := Finsupp.mem_support_iff.mpr h
    rw [size,dite_eq_left (show x.coeff.support.Nonempty from ⟨i,hi⟩)]
    exact Finset.le_sup' (fun j => ‖x.coeff j‖) hi

theorem size_le {x : Series K} {b : ℝ} (h : ∀ i, ‖x.coeff i‖ ≤ b) : x.size ≤ b := by
  obtain ⟨i,hi⟩ := x.size_attained
  exact hi.trans_le (h i)

@[simp] theorem size_zero : (0 : Series K).size = 0 := by simp [size]

@[simp] theorem size_single (i : ℝ) (a : K) : size (AddMonoidAlgebra.single i a) = ‖a‖ := by
  refine le_antisymm (size_le fun j => ?_) ?_
  · by_cases h : i = j <;> simp [h]
  · simpa using coeff_le (AddMonoidAlgebra.single i a) i

@[simp] theorem size_one : (1 : Series K).size = 1 := by
  change size (AddMonoidAlgebra.single (0 : ℝ) (1 : K)) = 1
  rw [size_single,norm_one]

theorem size_neg (x : Series K) : (-x).size = x.size := by
  apply le_antisymm
  · exact size_le fun i => by simpa using x.coeff_le i
  · exact size_le fun i => by simpa using (-x).coeff_le i

theorem first_max {x : Series K} (h : 0 < x.size) :
    ∃ a ∈ x.coeff.support, ‖x.coeff a‖ = x.size ∧
      ∀ i, i < a → ‖x.coeff i‖ < x.size := by
  classical
  let s := x.coeff.support.filter fun i => ‖x.coeff i‖ = x.size
  have mem (i : ℝ) (hi : ‖x.coeff i‖ = x.size) : i ∈ s :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (norm_pos_iff.mp (hi.symm ▸ h)), hi⟩
  obtain ⟨b,hb⟩ := x.size_attained
  obtain ⟨a,ha,min⟩ := s.exists_min_image id ⟨b,mem b hb.symm⟩
  obtain ⟨hs,he⟩ := Finset.mem_filter.mp ha
  exact ⟨a,hs,he,fun i hi => (x.coeff_le i).lt_of_ne fun h' =>
    hi.not_ge (min i (mem i h'))⟩

variable [IsUltrametricDist K]

theorem size_add_le (x y : Series K) : (x+y).size ≤ max x.size y.size := by
  refine size_le fun i => ?_
  simp only [AddMonoidAlgebra.coeff_add,_root_.add_apply]
  exact (norm_add_le_max _ _).trans (max_le_max (x.coeff_le i) (y.coeff_le i))

theorem sum_strict {β : Type*} (s : Finset β) (f : β → K) {c : ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h i (by simp))
      (ih fun j hj => h j (by simp [hj])))

theorem size_mul_le (x y : Series K) : (x*y).size ≤ x.size*y.size := by
  refine size_le fun i => ?_
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have nn := mul_nonneg x.size_nonneg y.size_nonneg
  refine norm_sum_le_of_forall_le_of_nonneg nn fun a _ => ?_
  rw [Finsupp.sum]
  refine norm_sum_le_of_forall_le_of_nonneg nn fun b _ => ?_
  split
  · rw [norm_mul]
    exact mul_le_mul (x.coeff_le a) (y.coeff_le b) (norm_nonneg _) x.size_nonneg
  · simpa

theorem size_mul (x y : Series K) : (x*y).size = x.size*y.size := by
  classical
  apply le_antisymm (size_mul_le x y)
  by_cases h : 0 < x.size*y.size
  · obtain ⟨a,ha,ha',ma⟩ := first_max (pos_of_mul_pos_left h y.size_nonneg)
    obtain ⟨b,hb,hb',mb⟩ := first_max (pos_of_mul_pos_right h x.size_nonneg)
    let s := x.coeff.support ×ˢ y.coeff.support
    let f := fun p : ℝ × ℝ =>
      if p.1+p.2 = a+b then x.coeff p.1 * y.coeff p.2 else (0:K)
    have m : (a,b) ∈ s := Finset.mem_product.mpr ⟨ha,hb⟩
    have ne : ‖f (a,b)‖ = x.size*y.size := by simp [f,norm_mul,ha',hb']
    have low : ‖∑ p ∈ s.erase (a,b), f p‖ < x.size*y.size := by
      refine sum_strict _ _ h ?_
      rintro ⟨i,j⟩ hij
      have hn : (i,j) ≠ (a,b) := (Finset.mem_erase.mp hij).1
      dsimp [f]
      split
      next eq =>
        rw [norm_mul]
        rcases lt_trichotomy i a with lt|e|gt
        · exact (mul_le_mul_of_nonneg_left (y.coeff_le j) (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_right (ma i lt) (pos_of_mul_pos_right h x.size_nonneg))
        · have : j = b := by linarith
          exact (hn (Prod.ext e this)).elim
        · exact (mul_le_mul_of_nonneg_right (x.coeff_le i) (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left (mb j (by linarith)) (pos_of_mul_pos_left h y.size_nonneg))
      · simpa
    have e : (x*y).coeff (a+b) = ∑ p ∈ s, f p := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum,← Finset.sum_product']
      rfl
    refine le_trans ?_ ((x*y).coeff_le (a+b))
    rw [e,← Finset.add_sum_erase _ _ m,norm_add_eq_max_of_norm_ne_norm (ne.symm ▸ low).ne',ne]
    exact le_max_left _ _
  · exact (le_of_not_gt h).trans (x*y).size_nonneg

def gauss (K : Type*) [NormedField K] [IsUltrametricDist K] :
    MulRingSeminorm (Series K) where
  toFun := size
  map_zero' := size_zero
  add_le' x y := (size_add_le x y).trans (max_le (le_add_of_nonneg_right y.size_nonneg)
    (le_add_of_nonneg_left x.size_nonneg))
  neg' := size_neg
  map_one' := size_one
  map_mul' := size_mul

def evaluate (K : Type*) [NormedField K] : Series K →ₐ[K] K :=
  AddMonoidAlgebra.lift K K ℝ 1

theorem evaluate_le (x : Series K) : ‖evaluate K x‖ ≤ x.size := by
  rw [evaluate, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  exact norm_sum_le_of_forall_le_of_nonneg x.size_nonneg fun i _ => by simpa using x.coeff_le i

def detector (K : Type*) [NormedField K] [IsUltrametricDist K] : Detector K (Series K) :=
  ⟨gauss K, evaluate K, evaluate_le⟩

def atZero (K : Type*) [NormedField K] : Series K →ₗ[K] K where
  toFun x := x.coeff 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

omit [IsUltrametricDist K] in
@[simp] theorem atZero_one : atZero K 1 = 1 := by
  change (AddMonoidAlgebra.single (0 : ℝ) (1 : K)).coeff 0 = 1
  simp

end Series
end SphereIntegrality
end
