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

public import LeanK6.ColoredSpheres.RibbonOperators.Full
public import LeanK6.ColoredSpheres.RibbonOperators.High
public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.ColoredSpheres.GradingOperators

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace LeanK6.Statements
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
attribute [local instance low] coeffCommutes tensModule

/-- U = Coker(HH₃(R,B) → HH₃(B,B)). -/
abbrev Coker (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B] :=
  targetHH k R B 3 ⧸ LinearMap.range (centralMap k R B 3)

/-- The part U_α: classes of cycles of multidegree α. -/
def cokerPart (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (α : Fin n → ℕ) : Submodule k (Coker e T hs R) where
  carrier := {x | ∃ z : targetCycles k B 3, concentrated C 𝓣 α z.val ∧
    (LinearMap.range (centralMap k R B 3)).mkQ (toClass k R B z) = x}
  zero_mem' := ⟨0,fun t => by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x+y,fun t => ?_,by simp⟩
    change synchronized _ 2 (x.val+y.val) = _ • (x.val+y.val)
    rw [map_add,hx t,hy t,smul_add]
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    refine ⟨c • x,fun t => ?_,rfl⟩
    change synchronized _ 2 (c • x.val) = _ • (c • x.val)
    rw [map_smul,hx t,smul_comm]

/-- The scaling automorphisms of B restrict to R. -/
theorem scale_restricts (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) (t : Fin n → k) :
    ∃ g : R →ₐ[k] R, ∀ r, algebraMap R B (g r) = scale C 𝓣 t (algebraMap R B r) := by
  have inv (r : R) : scale C 𝓣 t (algebraMap R B r) ∈ invSpace χ := by
    intro h
    rw [← show scale C 𝓣 t (χ h (algebraMap R B r)) = χ h (scale C 𝓣 t (algebraMap R B r)) from
      scale_equiv C 𝓣 t h _,hinv r h,map_smul]
  choose g hg using fun r => hall _ (inv r)
  let l : R →ₗ[k] R :=
    { toFun := g
      map_add' := fun a b => hinj (by rw [hg,map_add,map_add,map_add,hg,hg])
      map_smul' := fun a b => hinj (by
        rw [hg,RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,map_mul,hg,
          ← IsScalarTower.algebraMap_apply,AlgHom.commutes]) }
  exact ⟨AlgHom.ofLinearMap l (hinj (by rw [show l 1 = g 1 from rfl,hg,map_one,map_one]))
    (fun a b => hinj (by
      rw [show l (a*b) = g (a*b) from rfl,show l a = g a from rfl,show l b = g b from rfl,
        hg,map_mul,map_mul,map_mul,hg,hg])),hg⟩

/-- The parts U_α are independent. -/
theorem cokerPart_independent (R : Type u) [CommRing R] [Algebra k R] [Algebra R B]
    [IsScalarTower k R B] (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) :
    iSupIndep (cokerPart e T hs R) := by
  choose g hg using scale_restricts e T hs R hinj hinv hall
  let P : Submodule k (targetHH k R B 3) :=
    (LinearMap.range (centralMap k R B 3)).restrictScalars k
  let A (t : Fin n → k) : Module.End k (targetHH k R B 3 ⧸ P) :=
    P.mapQ P (Grading.hmap (scale C 𝓣 t))
      (fun x hx => Grading.hmap_range (scale C 𝓣 t) (g t) (hg t) x hx)
  let E : Coker e T hs R →ₗ[k] (targetHH k R B 3 ⧸ P) :=
    (Submodule.Quotient.restrictScalarsEquiv k
      (LinearMap.range (centralMap k R B 3))).symm.toLinearMap
  have hE (α : Fin n → ℕ) : cokerPart e T hs R α ≤ (fiber A α).comap E := by
    rintro _ ⟨z,hz,rfl⟩ t
    change P.mkQ (Grading.hmap (R:=R) (scale C 𝓣 t) (toClass k R B z)) = _ • P.mkQ (toClass k R B z)
    rw [← map_smul]
    refine congrArg P.mkQ (congrArg (targetBound k B 3).mkQ (Subtype.ext ?_))
    exact hz t
  intro α
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  have h2 : (⨆ β, ⨆ (_ : β ≠ α), cokerPart e T hs R β) ≤ (exceptAt A α).comap E :=
    iSup₂_le fun β hβ y hy => Submodule.subset_span ⟨β,hβ.symm,hE β hy⟩
  have h0 := Submodule.disjoint_def.mp (disjoint A α) (E x) (hE α hx) (h2 hy)
  exact (Submodule.Quotient.restrictScalarsEquiv k
    (LinearMap.range (centralMap k R B 3))).symm.map_eq_zero_iff.mp h0

end LeanK6.Statements
