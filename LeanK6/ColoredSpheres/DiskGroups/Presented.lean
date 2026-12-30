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

public import LeanK6.ColoredSpheres.DiskGroups.Generators
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8200
set_option maxRecDepth 5300

namespace Divisibility.InvariantHomology.DiskModel
open Module Coalgebra HopfAlgebra TensorProduct DirectSum
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open scoped TensorProduct

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)

abbrev Q := ⨁ i, (C i).X
abbrev inc (i : I) := DirectSum.lof k I (fun j => (C j).X) i

theorem Q_ext {M : Type*} [AddCommGroup M] [Module k M] {a b : Q C →ₗ[k] M}
    (h : ∀ i x, a (inc C i x) = b (inc C i x)) : a = b :=
  DirectSum.linearMap_ext k fun i => LinearMap.ext (h i)

def diagonal (z : J) : End k (Q C) :=
  DirectSum.toModule k I (Q C) fun i => (inc C i).comp ((C i).act z)

theorem diagonal_inc (z : J) (i : I) (x : (C i).X) :
    diagonal C z (inc C i x) = inc C i ((C i).act z x) :=
  DirectSum.toModule_lof k (φ := fun i => (inc C i).comp ((C i).act z)) i x

def action : J →ₐ[k] End k (Q C) where
  toFun := diagonal C
  map_one' := by
    apply Q_ext
    intro i x
    rw [diagonal_inc,map_one]; rfl
  map_mul' a b := by
    apply Q_ext
    intro i x
    change _ = diagonal C a (diagonal C b (inc C i x))
    rw [diagonal_inc,diagonal_inc,diagonal_inc,map_mul]; rfl
  map_zero' := by
    apply Q_ext
    intro i x
    rw [diagonal_inc,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  map_add' a b := by
    apply Q_ext
    intro i x
    rw [LinearMap.add_apply,diagonal_inc,diagonal_inc,diagonal_inc,map_add,
      LinearMap.add_apply,map_add]
  commutes' r := by
    apply Q_ext
    intro i x
    rw [diagonal_inc,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,LinearMap.smul_apply,
      map_smul]; rfl

theorem action_inc (z : J) (i : I) (x : (C i).X) :
    action C z (inc C i x) = inc C i ((C i).act z x) := diagonal_inc C z i x

abbrev Free := TensorAlgebra k (Q C)
def degreeTwo : Q C ⊗[k] Q C →ₗ[k] Free C :=
  (LinearMap.mul' k (Free C)).comp (TensorProduct.map (TensorAlgebra.ι k) (TensorAlgebra.ι k))

def relation : Q C ⊗[k] Q C →ₗ[k] Free C :=
  (degreeTwo C).comp (LinearMap.id - (T.block (action C) (action C)).toLinearMap)

def ideal : TwoSidedIdeal (Free C) := TwoSidedIdeal.span (Set.range (relation C T))

abbrev Presented := (ideal C T).ringCon.Quotient

def project : Free C →ₐ[k] Presented C T := RingCon.mkₐ k (ideal C T).ringCon

theorem project_surjective : Function.Surjective (project C T) :=
  RingCon.mkₐ_surjective (ideal C T).ringCon

theorem project_zero (x : Q C ⊗[k] Q C) : project C T (relation C T x) = 0 := by
  rw [← map_zero (project C T)]
  apply ((ideal C T).ringCon.eq).mpr
  exact TwoSidedIdeal.subset_span (Set.mem_range_self x)

def letterMap (i : I) : (C i).X →ₗ[k] Free C := (TensorAlgebra.ι k).comp (inc C i)

def generator (i : I) : (C i).X →ₗ[k] Presented C T :=
  (project C T).toLinearMap.comp (letterMap C i)

theorem degreeTwo_inc (i j : I) (x : (C i).X) (y : (C j).X) :
    degreeTwo C (inc C i x ⊗ₜ[k] inc C j y) = letterMap C i x * letterMap C j y := rfl

theorem relation_inc (i j : I) (x : (C i).X) (y : (C j).X) :
    relation C T (inc C i x ⊗ₜ[k] inc C j y) = letterMap C i x * letterMap C j y -
      ∑ l, letterMap C j ((C j).act (T.r l) y) * letterMap C i ((C i).act (T.l l) x) := by
  rw [relation,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap,T.block_tmul,map_sub,map_sum,degreeTwo_inc]
  simp only [action_inc,degreeTwo_inc]

theorem quadratic_generator : quadratic C T (generator C T) := by
  intro i j x y
  have h := project_zero C T (inc C i x ⊗ₜ[k] inc C j y)
  rw [relation_inc,map_sub,map_mul,map_sum,sub_eq_zero] at h
  simp only [map_mul] at h
  exact h

end Divisibility.InvariantHomology.DiskModel
end
