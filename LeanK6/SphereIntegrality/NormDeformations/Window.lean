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
public import LeanK6.SphereIntegrality.NormDeformations.Twist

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
open AddMonoidAlgebra
variable {K : Type} [NontriviallyNormedField K] {n : ℕ}
  {p q r s u v w z : Fin n → ℝ} {a b P : ℝ} {M N : Sq n K}

structure Window (P a : ℝ) (p q u v r s : Fin n → ℝ) (M : Sq n K) : Prop where
  pos : 0 < P
  left : ∀ i, Cong P (r i) (u i)
  right : ∀ i, Cong P (s i) (v i)
  cap : ∀ j l, ‖M j l‖ ≤ Real.exp (q l-p j+1)
  short : ∀ j l, Real.exp (q l-p j-a-1) < ‖M j l‖ → |s l-r j| < P/4

variable [IsUltrametricDist K]

theorem diff_monomial {x : K} {i j : ℝ} (h : Real.exp a < ‖x‖ → i = j) :
    Series.size (single i x - single j x) ≤ Real.exp a := by
  by_cases e : Real.exp a < ‖x‖
  · rw [h e,sub_self,Series.size_zero]
    exact (Real.exp_pos _).le
  rw [sub_eq_add_neg]
  exact (Series.size_add_le _ _).trans (by simp only [Series.size_neg,Series.size_single,max_self]; exact le_of_not_gt e)

namespace Window

theorem diff (h : Window P a p q u v r s M) :
    Cap p q (-a) (twist r s M - principal P u v M) := by
  intro i j
  rw [Matrix.sub_apply,twist,principal,of_apply,of_apply]
  apply diff_monomial
  intro e
  have b := h.short i j ((Real.exp_le_exp.mpr (by linarith)).trans_lt e)
  exact (central_eq ((h.right j).sub (h.left i)) (by linarith [h.pos])).symm

omit [IsUltrametricDist K] in
theorem pair {m t : Fin n → ℝ} (h : Window P a p q u v r s M)
    (g : Window P a q w v z m t N) (i j l : Fin n)
    (e : Real.exp (w l-p i+ -a) < ‖M i j * N j l‖) :
    s j-r i + (t l-m j) = central P (z l-u i) := by
  rw [norm_mul] at e
  have c₁ := h.short i j (by
    by_contra! le
    have k := mul_le_mul le (g.cap j l) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Real.exp_add,show q j-p i-a-1+(w l-q j+1) = w l-p i+ -a by ring] at k
    exact e.not_ge k)
  have c₂ := g.short j l (by
    by_contra! le
    have k := mul_le_mul (h.cap i j) le (norm_nonneg _) (Real.exp_pos _).le
    rw [← Real.exp_add,show q j-p i+1+(w l-q j-a-1) = w l-p i+ -a by ring] at k
    exact e.not_ge k)
  have cong := ((h.right j).sub (h.left i)).add ((g.right l).sub (g.left j))
  rw [show v j-u i+(z l-v j) = z l-u i by ring] at cong
  exact (central_eq cong ((abs_add_le _ _).trans_lt (by linarith))).symm

theorem prod {m t : Fin n → ℝ} (h : Window P a p q u v r s M)
    (g : Window P a q w v z m t N) :
    Cap p w (-a) (twist r s M * twist m t N - principal P u z (M*N)) := by
  intro i l
  simp only [Matrix.sub_apply,Matrix.mul_apply,twist,principal,of_apply,single_mul_single,
    single_sum,← Finset.sum_sub_distrib]
  exact Cap.sum_le _ (fun j _ => diff_monomial (h.pair g i j l))

theorem combine {m t d f : Fin n → ℝ} (h : Window P a p q u v r s M)
    (g : Window P a q w v z m t N) (d₀ : Window P a p w u z d f (M*N)) :
    Cap p w (-a) (twist r s M * twist m t N - twist d f (M*N)) := by
  simpa only [sub_sub_sub_cancel_right] using (h.prod g).sub d₀.diff

end Window

omit [IsUltrametricDist K] in
theorem both_twist {θ : ℝ} (h : ∀ i j, ‖M i j‖ ≤ Real.exp (q j-p i+a))
    (b : ∀ i j, ‖M i j‖ ≤ Real.exp (q j-p i+θ*a-(s j-r i))) :
    Both p q θ a (twist r s M) := by
  constructor
  · intro i j; rw [twist,of_apply,Series.size_single]; exact h i j
  · intro i j; exact Weight.single (b i j)

end Tilt
end SphereIntegrality
end
