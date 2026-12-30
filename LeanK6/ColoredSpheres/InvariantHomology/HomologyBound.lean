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

public import LeanK6.ColoredSpheres.InvariantHomology.Coker
public import LeanK6.ColoredSpheres.InvariantHomology.FreeTor

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar LeanK6.ColoredSpheres.Braid
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.Selection LeanK6.PeriodMaps.Unpack
universe u v
variable {k : Type u} {J : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))
local notation "D" => J ⊗[k] J
local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "B" => DiskAlg C 𝓣
local notation "χ" => diskAct C 𝓣

open scoped LeanK6.ColoredSpheres.Bar
open LeanK6.Statements (Coker cokerPart cokerPart_independent)
set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule

/-- **Proposition 3.5.** U = Coker(HH₃(R,B) → HH₃(B,B)) is a finite multigraded
R-module, i.e. U is the direct sum of the U_α and R_α U_β ⊂ U_{α+β}, and U_α = 0 when all α_i ≫ 0. -/
theorem proposition_3_5 (ht : Function.Surjective (T.doubled hs).drinfeld)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) :
    Module.Finite R (Coker e T hs R) ∧
    DirectSum.IsInternal (cokerPart e T hs R) ∧
    (∀ (α β : Fin n → ℕ) (a : R), scalarDegree C 𝓣 R α a → ∀ x ∈ cokerPart e T hs R β,
      a • x ∈ cokerPart e T hs R (α + β)) ∧
    ∃ N, ∀ α : Fin n → ℕ, (∀ i, N ≤ α i) → cokerPart e T hs R α = ⊥ := by
  obtain ⟨hR,hB⟩ := Divisibility.InvariantHomology.disk_finite e T hs R hinj hinv hall
  have := hR
  have := hB
  have hU : Module.Finite R (Coker e T hs R) := FreeResolution.finite_coker k R B 3
  have hG : DirectSum.IsInternal (cokerPart e T hs R) := by
    apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    refine ⟨cokerPart_independent e T hs R hinj hinv hall,?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨z,rfl⟩ := toClass_onto k R B y
    obtain ⟨s,h⟩ := cyclePart_sum C 𝓣 z
    rw [← h,map_sum,map_sum]
    exact Submodule.sum_mem _ fun α _ => Submodule.mem_iSup_of_mem α
      ⟨_,cyclePart_homogeneous C 𝓣 α z,rfl⟩
  have hmul : ∀ (α β : Fin n → ℕ) (a : R), scalarDegree C 𝓣 R α a →
      ∀ x ∈ cokerPart e T hs R β, a • x ∈ cokerPart e T hs R (α + β) := by
    rintro α β a ha _ ⟨z,hz,rfl⟩
    exact ⟨multiplyCycle k R B a z,scalarDegree.shift C 𝓣 R α β a ha z hz,rfl⟩
  refine ⟨hU,hG,hmul,?_⟩
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A:=k)
  obtain ⟨h,_,hh⟩ := coker_power (full C 𝓣 R) (centralMap k R B 3)
    (insert_away e T hs ht R hinj hinv hall 3)
  obtain ⟨ι,hι,x,d',hx,hd⟩ := Selection.generators C 𝓣 R hinv hall hinj
  exact high_vanish (cokerPart e T hs R) hG x d' hx (full C 𝓣 R)
    (fun p hp => Ideal.subset_span ⟨content d' p,hp,scalarDegree.mon C 𝓣 R x d' hd p⟩)
    (fun p β => hmul _ β _ (scalarDegree.mon C 𝓣 R x d' hd p)) h hh

/-- A high multidegree cycle maps to U_α. Its vanishing is exactly the
membership of the represented class in the central-insertion image. -/
theorem high_range (ht : Function.Surjective (T.doubled hs).drinfeld)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) :
    ∃ N, ∀ α : Fin n → ℕ, (∀ i, N ≤ α i) → ∀ z : targetCycles k B 3,
      concentrated C 𝓣 α z.val → toClass k R B z ∈ LinearMap.range (centralMap k R B 3) := by
  obtain ⟨_,_,_,N,hN⟩ := proposition_3_5 e T hs ht R hinj hinv hall
  refine ⟨N,fun α hα z hz => ?_⟩
  have h : (LinearMap.range (centralMap k R B 3)).mkQ (toClass k R B z) ∈
      cokerPart e T hs R α := ⟨z,hz,rfl⟩
  rw [hN α hα,Submodule.mem_bot] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h

omit [IsAlgClosed k] [CharZero k] in
/-- Chain-level statement for §4.5. Lift the source class to a cycle and
express equality of target classes by a Hochschild boundary. -/
theorem disk_high [IsAlgClosed k] [CharZero k] (ht : Function.Surjective (T.doubled hs).drinfeld) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra R B)
      (_ : IsScalarTower k R B), (∀ r : R, algebraMap R B r ∈ invSpace χ) ∧
        Sphere.HighChains e T hs R := by
  obtain ⟨R,R₀,R₁,R₂,R₃,hinv,hall,hinj⟩ := fixed_exists C 𝓣
  let _ := R₀
  let _ := R₁
  let _ := R₂
  let _ := R₃
  obtain ⟨N,high⟩ := high_range e T hs ht R hinj hinv hall
  refine ⟨R,R₀,R₁,R₂,R₃,hinv,N,?_⟩
  intro α hα z hz hcy
  obtain ⟨w,hw⟩ := high α hα ⟨z,hcy⟩ hz
  obtain ⟨v,rfl⟩ := (bdR k R B (relD k R B) 3).mkQ_surjective w
  exact ⟨v.val,(Submodule.Quotient.eq (bdR k R B (differential k B) 3)).mp hw.symm⟩

end Divisibility.InvariantHomology
