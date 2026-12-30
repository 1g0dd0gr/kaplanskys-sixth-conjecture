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
public import LeanK6.SphereIntegrality.NormDeformations.Cap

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

def Cong (P x y : ℝ) : Prop := ∃ k : ℤ, x - y = k * P

namespace Cong
variable {x y t x' y' : ℝ}

theorem refl (P x : ℝ) : Cong P x x := ⟨0,by simp⟩

theorem symm (h : Cong P x y) : Cong P y x := by
  obtain ⟨k,h⟩ := h
  exact ⟨-k,by rw [Int.cast_neg,neg_mul,← h,neg_sub]⟩

theorem trans (h : Cong P x y) (g : Cong P y t) : Cong P x t := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  exact ⟨k+l,by rw [Int.cast_add,add_mul,← h,← g]; ring⟩

theorem sub (h : Cong P x y) (g : Cong P x' y') : Cong P (x-x') (y-y') := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  exact ⟨k-l,by rw [Int.cast_sub,sub_mul,← h,← g]; ring⟩

theorem add (h : Cong P x y) (g : Cong P x' y') : Cong P (x+x') (y+y') := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  exact ⟨k+l,by rw [Int.cast_add,add_mul,← h,← g]; ring⟩

theorem eq_of_short (h : Cong P x y) (e : |x-y| < P) : x = y := by
  obtain ⟨k,h⟩ := h
  by_cases z : k = 0
  · rw [z,Int.cast_zero,zero_mul] at h; exact sub_eq_zero.mp h
  have hP := (abs_nonneg _).trans e.le
  rw [h,abs_mul,abs_of_nonneg hP] at e
  have u : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs z
  exact (e.not_ge (le_mul_of_one_le_left hP u)).elim

end Cong

def central (P x : ℝ) : ℝ := open Classical in
  if h : ∃ y, Cong P y x ∧ |y| < P/2 then h.choose else 0

theorem central_eq {x y : ℝ} (h : Cong P y x) (s : |y| < P/2) : central P x = y := by
  have e : ∃ z, Cong P z x ∧ |z| < P/2 := ⟨y,h,s⟩
  rw [central,dite_eq_left e]
  exact (e.choose_spec.1.trans h.symm).eq_of_short
    ((abs_sub _ _).trans_lt (by linarith [e.choose_spec.2]))

def twist (r s : Fin n → ℝ) (M : Sq n K) : Sq n (Series K) :=
  Matrix.of fun j l => single (s l-r j) (M j l)

def principal (P : ℝ) (u v : Fin n → ℝ) (M : Sq n K) : Sq n (Series K) :=
  Matrix.of fun j l => single (central P (v l-u j)) (M j l)

theorem single_sum (d : ℝ) (f : Fin n → K) :
    single d (∑ i, f i) = ∑ i, (single d (f i) : Series K) :=
  map_sum (singleAddHom d) f _

theorem twist_mul (r s v : Fin n → ℝ) (M N : Sq n K) :
    twist r s M * twist s v N = twist r v (M*N) := by
  apply Matrix.ext
  intro j k
  simp only [twist,Matrix.mul_apply,of_apply,single_mul_single,single_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [show s i - r j + (v k-s i) = v k-r j by ring])

theorem twist_one (r : Fin n → ℝ) : twist r r (1 : Sq n K) = 1 := by
  apply Matrix.ext
  intro j k
  by_cases e : j = k
  · subst k; simp only [twist,of_apply,Matrix.one_apply_eq,sub_self,AddMonoidAlgebra.one_def]
  · simp only [twist,of_apply,Matrix.one_apply_ne e,AddMonoidAlgebra.single_zero]

theorem value_twist (r s : Fin n → ℝ) (M : Sq n K) : value K n (twist r s M) = M := by
  apply Matrix.ext
  intro i j
  change Series.evaluate K (single (s j-r i) (M i j)) = _
  rw [Series.evaluate,lift_single,MonoidHom.one_apply,smul_eq_mul,mul_one]

def twistUnit (r s : Fin n → ℝ) (M : IsoMat n K) : IsoMat n (Series K) :=
  ⟨twist r s M.val,twist s r (M⁻¹).val, by rw [twist_mul,Units.mul_inv,twist_one],
    by rw [twist_mul,Units.inv_mul,twist_one]⟩

theorem twistUnit_one (r : Fin n → ℝ) : twistUnit r r (1 : IsoMat n K) = 1 :=
  Units.ext (twist_one r)

end Tilt
end SphereIntegrality
end
