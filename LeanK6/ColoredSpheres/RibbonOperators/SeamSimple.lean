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

public import LeanK6.ColoredSpheres.RibbonOperators.SeamSimpleSum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 120000

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators.SeamSimple
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open Module Coalgebra HopfAlgebra TensorProduct
open scoped Classical

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

variable (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))

include hs in
theorem simple_twists (i : Fin n) :
    ∃ u : kˣ, simple e i T.curl = (u : k) • 1 ∧
      simple e i T.twist = (↑(u⁻¹) : k) • 1 := by
  by_cases hi : Nonempty (Fin (d i))
  · obtain ⟨a,ha⟩ := T.simple_scalar e i hs
    have left : simple e i T.curl * simple e i T.twist = 1 := by
      rw [← map_mul,T.curl_twist hs,map_one]
    have hne : a ≠ 0 := by
      intro hz
      rw [ha,hz,zero_smul,zero_mul] at left
      exact zero_ne_one left
    refine ⟨Units.mk0 a hne,ha,?_⟩
    rw [ha,smul_mul_assoc,one_mul] at left
    change simple e i T.twist = a⁻¹ • (1 : Module.End k (Fin (d i) → k))
    exact (inv_smul_smul₀ hne _).symm.trans
      (congrArg (fun x : Module.End k (Fin (d i) → k) => a⁻¹ • x) left)
  · let _ := not_nonempty_iff.mp hi
    exact ⟨1,Subsingleton.elim _ _,Subsingleton.elim _ _⟩

include hs in
theorem decomposition (V : Label k J) :
    ∃ θ : Fin n → kˣ, ∀ i,
      simple e i T.curl = (θ i : k) • 1 ∧
      simple e i T.twist = (↑((θ i)⁻¹) : k) • 1 ∧
      (∀ y a, decomp e V (V.act T.curl y) i a = (θ i : k) • decomp e V y i a) ∧
      (∀ y a, decomp e V (V.act T.twist y) i a = (↑((θ i)⁻¹) : k) • decomp e V y i a) := by
  choose θ hz hz' using simple_twists e T hs
  refine ⟨θ,fun i => ⟨hz i,hz' i,?_,?_⟩⟩
  · intro y a
    rw [decomp_action,hz,LinearMap.smul_apply,one_apply_eq_self]
  · intro y a
    rw [decomp_action,hz',LinearMap.smul_apply,one_apply_eq_self]

theorem power_of_blocks (V : Label k J) (g : J) (θ : Fin n → kˣ)
    (ht : ∀ i, simple e i g = (θ i : k) • 1)
    (hV : ∀ i y a, decomp e V (V.act g y) i a = (θ i : k) • decomp e V y i a)
    {r : ℕ} (hr : ∀ i, simple e i g ^ r = 1) : V.act g ^ r = 1 := by
  apply LinearMap.ext
  intro y
  apply (decomp e V).injective
  funext i a
  have f (p : ℕ) : decomp e V ((V.act g ^ p) y) i a =
      (simple e i g ^ p) (decomp e V y i a) := by
    induction p with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ p ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,hV,ih]
      rw [ht,LinearMap.smul_apply,one_apply_eq_self]
  rw [f,hr]
  rfl

theorem inverse_pow {A : Type*} [Monoid A] {x y : A} (l : x * y = 1) (q : y * x = 1)
    {r : ℕ} (h : x ^ r = 1) : y ^ r = 1 := by
  have comm : Commute x y := l.trans q.symm
  have g := comm.mul_pow r
  rw [l,h,one_pow,one_mul] at g
  exact g.symm

include hs in
theorem curl_pow {r : ℕ} (h : ∀ i, simple e i T.curl ^ r = 1) (V : Label k J) :
    V.act T.curl ^ r = 1 := by
  obtain ⟨θ,hθ⟩ := decomposition e T hs V
  exact power_of_blocks e V T.curl θ (fun i => (hθ i).1) (fun i => (hθ i).2.2.1) h

end LeanK6.ColoredSpheres.Braid.RibbonOperators.SeamSimple
end
