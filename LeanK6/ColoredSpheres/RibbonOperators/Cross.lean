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

public import Mathlib.LinearAlgebra.Dual.Defs
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

@[expose] public section

/-! # Quasitriangular data and the factorizability morphism -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

/-- The two lists of legs stand for the R-matrix before the flip. -/
structure Crossing (k J : Type*) [Field k] [Ring J] [HopfAlgebra k J] where
  n : ℕ
  l : Fin n → J
  r : Fin n → J
  inter : ∀ g : J, (∑ i, l i ⊗ₜ[k] r i) * comul g =
    TensorProduct.comm k J J (comul g) * (∑ i, l i ⊗ₜ[k] r i)
  hex_l : (∑ i, comul (R:=k) (l i) ⊗ₜ[k] r i) =
    ∑ i, ∑ j, (l i ⊗ₜ[k] l j) ⊗ₜ[k] (r i * r j)
  hex_r : (∑ i, l i ⊗ₜ[k] comul (R:=k) (r i)) =
    ∑ i, ∑ j, (l i * l j) ⊗ₜ[k] (r j ⊗ₜ[k] r i)
  counit_l : ∑ i, counit (R:=k) (l i) • r i = 1
  counit_r : ∑ i, counit (R:=k) (r i) • l i = 1

namespace Crossing
variable (T : Crossing k J)

def raw : J ⊗[k] J := ∑ i, T.l i ⊗ₜ[k] T.r i

def flip : J ⊗[k] J := ∑ i, T.r i ⊗ₜ[k] T.l i

def curl : J := ∑ i, T.r i * antipode k (T.l i)

theorem inter_raw (g : J) : T.raw * comul g = TensorProduct.comm k J J (comul g) * T.raw :=
  T.inter g

theorem flip_raw : TensorProduct.comm k J J T.raw = T.flip := by
  simp only [raw,flip,map_sum,TensorProduct.comm_tmul]

def monodromy : J ⊗[k] J := T.flip * T.raw

theorem monodromy_sum : T.monodromy =
    ∑ i, ∑ j, (T.r i * T.l j) ⊗ₜ[k] (T.l i * T.r j) := by
  simp only [monodromy,flip,raw,Finset.sum_mul,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]
  exact Finset.sum_comm

def drinfeld : Module.Dual k J →ₗ[k] J where
  toFun f := ∑ i, ∑ j, f (T.r i * T.l j) • (T.l i * T.r j)
  map_add' f g := by simp only [LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a f := by simp only [LinearMap.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_assoc]

theorem drinfeld_apply (f : Module.Dual k J) :
    T.drinfeld f = ∑ i, ∑ j, f (T.r i * T.l j) • (T.l i * T.r j) := rfl

def reindex {ι : Type*} [Fintype ι] (L R : ι → J)
    (inter : ∀ g : J, (∑ i, L i ⊗ₜ[k] R i) * comul g =
      TensorProduct.comm k J J (comul g) * (∑ i, L i ⊗ₜ[k] R i))
    (hex_l : (∑ i, comul (R:=k) (L i) ⊗ₜ[k] R i) =
      ∑ i, ∑ j, (L i ⊗ₜ[k] L j) ⊗ₜ[k] (R i * R j))
    (hex_r : (∑ i, L i ⊗ₜ[k] comul (R:=k) (R i)) =
      ∑ i, ∑ j, (L i * L j) ⊗ₜ[k] (R j ⊗ₜ[k] R i))
    (counit_l : ∑ i, counit (R:=k) (L i) • R i = 1)
    (counit_r : ∑ i, counit (R:=k) (R i) • L i = 1) :
    Crossing k J := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,L ∘ e,R ∘ e,?_,?_,?_,?_,?_⟩
  · intro g
    simp only [Function.comp_apply, e.sum_comp (fun i => L i ⊗ₜ[k] R i)]
    exact inter g
  · simp only [Function.comp_apply, e.sum_comp (fun i => comul (R:=k) (L i) ⊗ₜ[k] R i)]
    rw [hex_l,← e.sum_comp (fun i => ∑ j, (L i ⊗ₜ[k] L j) ⊗ₜ[k] (R i * R j))]
    exact Finset.sum_congr rfl fun i _ => (e.sum_comp (fun j => (L (e i) ⊗ₜ[k] L j) ⊗ₜ[k] (R (e i) * R j))).symm
  · simp only [Function.comp_apply, e.sum_comp (fun i => L i ⊗ₜ[k] comul (R:=k) (R i))]
    rw [hex_r,← e.sum_comp (fun i => ∑ j, (L i * L j) ⊗ₜ[k] (R j ⊗ₜ[k] R i))]
    exact Finset.sum_congr rfl fun i _ => (e.sum_comp (fun j => (L (e i) * L j) ⊗ₜ[k] (R j ⊗ₜ[k] R (e i)))).symm
  · exact (e.sum_comp (fun i => counit (R:=k) (L i) • R i)).trans counit_l
  · exact (e.sum_comp (fun i => counit (R:=k) (R i) • L i)).trans counit_r

end Crossing

end LeanK6.ColoredSpheres.Braid
