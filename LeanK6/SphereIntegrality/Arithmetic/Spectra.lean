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

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
We recover the multiplicities of weights zero and one from the trace counts.
Each reciprocal Frobenius eigenvalue of weight w has norm q^w for q = (#k)^(-1/2).
The weight is at least the cohomological degree and is zero in degree zero.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Polynomial
structure Graded (q : ℝ) where
  size : ℕ
  eigen : Fin size → ℂ
  degree : Fin size → ℕ
  weight : Fin size → ℕ
  bound : ∀ i, degree i ≤ weight i
  constant : ∀ i, degree i = 0 → weight i = 0
  pure : ∀ i, ‖eigen i‖ = q ^ weight i
namespace Graded
variable {q : ℝ} (A B : Graded q)
def count (w : ℕ) := (Finset.univ.filter (fun i => A.weight i = w)).card

def test (f : ℂ → ℂ) : ℂ :=
  ∑ i, (-1 : ℂ) ^ A.degree i * f (A.eigen i)

def moment (n : ℕ) : ℂ := A.test (fun z => z^n)

theorem congr (f g : ℂ → ℂ) (h : ∀ i, f (A.eigen i) = g (A.eigen i)) :
    A.test f = A.test g :=
  Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) (h i))

theorem polynomial (h : ∀ n, 0 < n → A.moment n = B.moment n) (P : ℂ[X]) :
    A.test (fun z => z * P.eval z) = B.test (fun z => z * P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [test,eval_add,mul_add,Finset.sum_add_distrib] at *
    exact congrArg₂ (·+·) hP hQ
  | monomial n c =>
    have e : (fun z => z * eval z (monomial n c)) = (fun z : ℂ => z^(n+1)*c) := by
      funext z
      rw [eval_monomial,pow_succ]; ac_rfl
    rw [e]
    simpa only [moment,test,Finset.sum_mul,mul_assoc] using
      congrArg (· * c) (h (n+1) (Nat.succ_pos n))

theorem transfer (h : ∀ n, 0 < n → A.moment n = B.moment n) (f : ℂ → ℂ)
    (hf : f 0 = 0) : A.test f = B.test f := by
  classical
  let s := Finset.univ.image A.eigen ∪ Finset.univ.image B.eigen
  let P := Lagrange.interpolate s id (fun z => f z / z)
  have r (x : ℂ) (hx : x ∈ s) : x * P.eval x = f x := by
    have hP : P.eval x = f x / x :=
      Lagrange.eval_interpolate_at_node (fun z => f z / z) (Set.injOn_id _) hx
    rw [hP]
    by_cases e : x = 0
    · simp [e,hf]
    · exact mul_div_cancel₀ _ e
  exact (A.congr _ _ (fun i => r (A.eigen i)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).symm.trans
      ((A.polynomial B h P).trans (B.congr _ _ (fun i => r (B.eigen i)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))

theorem low (hq : 0 < q) (hlt : q < 1) (w : ℕ) (hw : w ≤ 1) :
    A.test (fun z => if ‖z‖ = q^w then 1 else 0) =
      (-1 : ℂ)^w * (A.count w : ℂ) := by
  unfold test count
  rw [← Finset.sum_boole,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : ‖A.eigen i‖ = q^w ↔ A.weight i = w := by
    rw [A.pure,(pow_right_strictAnti₀ hq hlt).injective.eq_iff]
  simp only [eq]
  split
  · rename_i he
    have hd := A.bound i
    have hd' := A.constant i
    rw [show A.degree i = w by omega]
  · simp

theorem count_low (hq : 0 < q) (hlt : q < 1)
    (h : ∀ n, 0 < n → A.moment n = B.moment n) (w : ℕ) (hw : w ≤ 1) :
    A.count w = B.count w := by
  have tr := A.transfer B h (fun z => if ‖z‖ = q^w then 1 else 0)
    (by simp [(pow_pos hq w).ne])
  rw [A.low hq hlt w hw,B.low hq hlt w hw] at tr
  exact Nat.cast_injective (R:=ℂ) (mul_left_cancel₀ (by simp) tr)

end Graded
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
