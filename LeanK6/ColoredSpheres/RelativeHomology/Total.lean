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

public import LeanK6.ColoredSpheres.RelativeHomology.Generators

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The weight of a monomial is its total multidegree. Invariant algebra elements of full
content generate the ideal considered here.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.ColoredSpheres.Bar FourFaces Unpack
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3600
universe u v w
variable {k : Type u} {J : Type v} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} [DecidableEq I] [Fintype I] (C : I → Label k J)
  (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
local notation "B" => DiskAlg C T
open LeanK6.ColoredSpheres
variable (R : Type (max u w)) [CommRing R] [Algebra k R]
  [Algebra R (DiskAlg C T)] [IsScalarTower k R (DiskAlg C T)]
attribute [local instance low] coeffCommutes tensModule
local notation "a₀" => algebraMap R (DiskAlg C T)

variable {ι : Type*} [Fintype ι]

theorem weight_total (t : I → k) (d : ι → I → ℕ) (e : ι → ℕ) :
    RibbonOperators.weight t (content d e) = ∏ i, (RibbonOperators.weight t (d i)) ^ (e i) := by
  simp only [RibbonOperators.weight,content,← Finset.prod_pow]
  simp_rw [← pow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.mul_comm (e i)]

theorem scalarDegree.mon (x : ι → R) (d : ι → I → ℕ)
    (hx : ∀ i, scalarDegree C T R (d i) (x i)) (e : ι → ℕ) :
    scalarDegree C T R (content d e) (ColoredSpheres.mon x e) := by
  intro t
  change scale C T t (a₀ (ColoredSpheres.mon x e)) =
    RibbonOperators.weight t (content d e) • a₀ (ColoredSpheres.mon x e)
  classical
  have he (i : ι) : scale C T t (a₀ (x i)) = RibbonOperators.weight t (d i) • a₀ (x i) := hx i t
  have h (s : Finset ι) : scale C T t (a₀ (∏ i ∈ s, x i ^ e i)) =
      (∏ i ∈ s, (RibbonOperators.weight t (d i)) ^ (e i)) • a₀ (∏ i ∈ s, x i ^ e i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,map_mul,map_mul,map_pow,map_pow,
        he,ih,smul_pow,smul_mul_assoc,mul_smul_comm,mul_smul]
  unfold ColoredSpheres.mon
  rw [weight_total]
  exact h _

def full : Ideal R :=
  Ideal.span {x | ∃ α : I → ℕ, (∀ i, 0 < α i) ∧ scalarDegree C T R α x}

theorem surj_away
    (hloc : ∀ (m : Ideal R) [m.IsMaximal] (x : R) (_ : x ∉ m) (α : I → ℕ),
      (∀ i, 0 < α i) → (∀ t, scale C T t (a₀ x) = RibbonOperators.weight t α • a₀ x) →
      Function.Surjective (LocalizedModule.map m.primeCompl (centralMap k R B 3))) :
    SurjAway (full C T R) (centralMap k R B 3) := by
  intro m _ h
  by_contra nh
  apply h
  apply Ideal.span_le.mpr
  rintro x ⟨α,hα,hx⟩
  by_contra hxm
  exact nh (hloc m x hxm α hα hx)

end LeanK6.PeriodMaps.Selection

