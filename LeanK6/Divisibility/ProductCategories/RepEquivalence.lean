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
public import LeanK6.Divisibility.ProductCategories.RepBlocks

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

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] {n : ℕ} {d : Fin n → ℕ}
  (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))

local notation "𝒞" => RepCat K H
local notation "𝓔" => RepCat K E
local notation "O" => ordinary b hb be hbe

namespace RepBlocks

local notation "b₂" => Basis.reindex be (Equiv.symm (cellEquiv d))
local notation "hb₂" => reindex_fits d be hbe

def externalSimple (k : Fin (n*n)) : Pair K 𝒞 :=
  ⟨standard b hb (unprod k).1,standard b hb (unprod k).2⟩

theorem external_entry (k : Fin (n*n)) (a : BlockIx (tensorSizes d d))
    (r s : Fin (tensorSizes d d k)) :
    (standard b₂ hb₂ k).ρ (b₂ a) r s =
      (outer b hb be hbe (externalSimple b hb k)).ρ (b₂ a)
        (splitCoord d k r) (splitCoord d k s) := by
  rw [standard_entry,Basis.reindex_apply,Equiv.symm_symm]
  let q := splitCoord d k
  let u := (unprod k).1
  let v := (unprod k).2
  have h := congrFun (congrFun
    (outer_basis b hb be hbe (externalSimple b hb k) (cellEquiv d a).1 (cellEquiv d a).2)
      (q r)) (q s)
  refine Eq.trans ?_ h.symm
  change _ = (standard b hb u).ρ (b (cellEquiv d a).1) (q r).1 (q s).1 *
    (standard b hb v).ρ (b (cellEquiv d a).2) (q r).2 (q s).2
  rw [standard_entry,standard_entry]
  have e : a = ⟨k,r,s⟩ ↔
      (cellEquiv d a).1 = ⟨u,(q r).1,(q s).1⟩ ∧ (cellEquiv d a).2 = ⟨v,(q r).2,(q s).2⟩ :=
    (cellEquiv d).injective.eq_iff.symm.trans Prod.ext_iff
  rw [if_congr e rfl rfl]
  simp only [ite_and,ite_mul,one_mul,zero_mul]

def externalIso (k : Fin (n*n)) :
    standard b₂ hb₂ k ≅ (O).obj (externalSimple b hb k) := by
  refine RepCat.permIso (splitCoord d k) ?_
  apply (mem_arrows b₂ hb₂ _ _ _).mp
  intro a
  exact (Rep.shift_eq (splitCoord d k) _ _ (external_entry b hb be hbe k a)).symm

variable [∀ i, NeZero (d i)] (X : RepCat K E)

def externalSum : Mat_ (Pair K 𝒞) :=
  ⟨labels b₂ hb₂ X,fun a => externalSimple b hb a.1⟩

def externalSumIso [HasFiniteBiproducts (RepCat K E)] :
    (Mat_.lift O).obj (externalSum b hb be hbe X) ≅ X :=
  (biproduct.mapIso (fun a : labels b₂ hb₂ X => (externalIso b hb be hbe a.1).symm)) ≪≫
    split b₂ hb₂ X

end RepBlocks

def ordinaryEquivalence [∀ i, NeZero (d i)] :
    Mat_ (Pair K 𝒞) ≌ 𝓔 := by
  letI := repSums K E
  haveI : (Mat_.lift O).IsEquivalence := {
    faithful := lift_faithful O
    full := lift_full O
    essSurj := ⟨fun X => ⟨_,⟨RepBlocks.externalSumIso b hb be hbe X⟩⟩⟩ }
  exact (Mat_.lift O).asEquivalence

end LeanK6.Divisibility.ProductCenter
end
