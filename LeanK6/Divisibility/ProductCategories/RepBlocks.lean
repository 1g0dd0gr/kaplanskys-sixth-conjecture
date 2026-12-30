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
public import LeanK6.Divisibility.ProductCategories.RepSum
public import LeanK6.Divisibility.TensorProducts.BasisIndex

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped Kronecker

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RepBlocks

open LeanK6.TraceBounds.Center

section Single

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
  {n : ℕ} {d : Fin n → ℕ}
  (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))

def standard (i : Fin n) : RepCat K H := rep b hb (Split.scalarUnit K d i)

theorem standard_entry (i : Fin n) (a : BlockIx d) (r s : Fin (d i)) :
    (standard b hb i).ρ (b a) r s = if a = ⟨i,r,s⟩ then 1 else 0 := by
  change Block.actionHom b hb (Split.scalarUnit K d i) (b a) r s = _
  rw [Block.basis_entry,Split.scalar_unit_app]

def algebraMapBlocks : H →ₐ[K] SplitAlg K d :=
  AlgHom.pi (fun i => (standard b hb i).ρ)

theorem blockEntry (x : H) (i : Fin n) (r s : Fin (d i)) :
    algebraMapBlocks b hb x i r s = b.equivFun x ⟨i,r,s⟩ := by
  change (standard b hb i).ρ x r s = _
  have e := congrArg (fun z => (standard b hb i).ρ z r s) (b.sum_repr x)
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    standard_entry,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  exact e.symm

def algebraEquivalence : H ≃ₐ[K] SplitAlg K d := by
  refine AlgEquiv.ofBijective (algebraMapBlocks b hb) ⟨?_,?_⟩
  · intro x y eq
    apply b.equivFun.injective
    funext ⟨i,r,s⟩
    rw [← blockEntry b hb,← blockEntry b hb,eq]
  · intro x
    let v : BlockIx d → K := fun a => x a.1 a.2.1 a.2.2
    refine ⟨b.equivFun.symm v,?_⟩
    funext i
    ext r s
    rw [blockEntry,LinearEquiv.apply_symm_apply]

variable [∀ i, NeZero (d i)] (X : RepCat K H)
local notation "A" => toAct b hb X.ρ

abbrev cuts (i : Fin n) := cut ((A).pieces.E i) ((A).pieces.idem i)
abbrev labels := Labels A (cuts b hb X)
local notation "D" => cuts b hb X

def colHom (a : labels b hb X) : standard b hb a.1 ⟶ X :=
  RepCat.ofMat (col A D a) (by
    apply (mem_arrows b hb (standard b hb a.1).ρ X.ρ _).mp
    unfold standard
    rw [rep_act]
    exact Split.col_mem A D a)

def rowHom (a : labels b hb X) : X ⟶ standard b hb a.1 :=
  RepCat.ofMat (row A D a) (by
    apply (mem_arrows b hb X.ρ (standard b hb a.1).ρ _).mp
    unfold standard
    rw [rep_act]
    exact Split.row_mem A D a)

def split [HasFiniteBiproducts (RepCat K H)] :
    (⨁ fun a : labels b hb X => standard b hb a.1) ≅ X := by
  refine sumIso _ X (colHom b hb X) (rowHom b hb X) ?_ ?_ ?_
  · rintro ⟨i,a⟩
    exact RepCat.hom_ext ((row_col A D i a a).trans (ite_eq_left rfl))
  · rintro ⟨i,a⟩ ⟨j,c⟩ h
    apply RepCat.hom_ext
    change row A D ⟨j,c⟩ * col A D ⟨i,a⟩ = 0
    by_cases e : i = j
    · subst j
      rw [row_col,ite_eq_right (fun k => h (by rw [k]))]
    · exact row_col_off _ _ _ _ (Ne.symm e)
  · apply RepCat.hom_ext
    rw [RepCat.mat_sum,RepCat.mat_id]
    exact total A D

end Single

end RepBlocks

end LeanK6.Divisibility.ProductCenter
end
