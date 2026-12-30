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

public import LeanK6.LinkInvariants.Framing.Forget
public import LeanK6.ColoredSpheres.RibbonOperators.TwistOrders

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Framing
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon
open scoped Kronecker Matrix
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

inductive TwistProduct : K → Prop
  | one : TwistProduct 1
  | positive (i : Fin n) {z : K} : slot ρ i (T.reverse hs).curl = z • 1 → TwistProduct z
  | negative (i : Fin n) {z : K} :
      slot ρ i ((T.reverse hs).reverse hs).curl = z • 1 → TwistProduct z
  | mul {x y : K} : TwistProduct x → TwistProduct y → TwistProduct (x*y)
  | inv {z : K} : TwistProduct z → TwistProduct z⁻¹

include hs in
theorem slot_order (i : Fin n) {z : K} (hz : slot ρ i T.curl = z • 1) :
    ∃ r : ℕ, 0 < r ∧ z ^ r = 1 := by
  obtain ⟨r,hr,he⟩ := T.twist_exponent ρ hs
  have h : ((z ^ r) • (1 : Matrix (Fin (d i)) (Fin (d i)) K)) = 1 := by
    rw [← one_pow r,← smul_pow,← hz,← map_pow,he,map_one,one_pow]
  refine ⟨r,hr,?_⟩
  simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using
    congrFun (congrFun h 0) 0

variable {ρ T hs} in
theorem TwistProduct.torsion {z : K} (h : TwistProduct ρ T hs z) :
    ∃ r : ℕ, 0 < r ∧ z ^ r = 1 := by
  induction h with
  | one => exact ⟨1,Nat.one_pos,one_pow _⟩
  | positive i e => exact slot_order ρ (T.reverse hs) hs i e
  | negative i e => exact slot_order ρ ((T.reverse hs).reverse hs) hs i e
  | inv _ ih =>
    obtain ⟨r,hr,e⟩ := ih
    exact ⟨r,hr,by rw [inv_pow,e,inv_one]⟩
  | mul _ _ ih ik =>
    obtain ⟨r,hr,e⟩ := ih
    obtain ⟨s,hs,f⟩ := ik
    exact ⟨r*s,Nat.mul_pos hr hs,by
      rw [mul_pow,pow_mul,e,one_pow,mul_comm r s,pow_mul,f,one_pow,one_mul]⟩

variable [CharZero K]

theorem turn_matrix (i : Fin n) (o : Bool) :
    Links.value (Code.simple ρ) T hs (curlR (strand i o)) =
      act (Code.simple ρ) (strand i o) (T.reverse hs).curl := by
  ext x y
  rw [value_curlR,T.curl_reverse hs,← curl_sides T hs ρ]
  simp only [Rep.cross_entry,map_sum,map_mul,Matrix.sum_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]

theorem scalar_turn (i : Fin n) (o : Bool) :
    ∃ z : K, slot ρ i (T.reverse hs).curl = z • 1 ∧
      Links.value (Code.simple ρ) T hs (curlR (strand i o)) = z • 1 := by
  let U := T.reverse hs
  obtain ⟨z,hz⟩ := central_scalar ρ i U.curl (U.curl_commute hs)
  refine ⟨z,hz,?_⟩
  rw [turn_matrix]
  cases o
  · change Rep.dual (slot ρ i) U.curl = z • (1 : Matrix (Fin (d i)) (Fin (d i)) K)
    rw [Rep.dual_apply,U.antipode_curl ρ hs,hz,Matrix.transpose_smul,Matrix.transpose_one]
  · exact hz

theorem scalar_inverse (i : Fin n) (o : Bool) :
    ∃ z : K, slot ρ i ((T.reverse hs).reverse hs).curl = z • 1 ∧
      Links.value (Code.simple ρ) T hs (inverseCurl (strand i o)) = z • 1 := by
  have he : Links.value (Code.simple ρ) T hs (inverseCurl (strand i o)) =
      Links.value (Code.simple ρ) (T.reverse hs) hs (curlR (strand i o)) := by
    cases o <;> rfl
  rw [he]
  exact scalar_turn ρ (T.reverse hs) hs i o

end LeanK6.Divisibility.Framing
end
