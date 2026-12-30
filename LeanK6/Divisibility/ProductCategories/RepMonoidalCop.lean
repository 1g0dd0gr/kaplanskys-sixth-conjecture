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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCoherence
public import Mathlib.CategoryTheory.Monoidal.Opposite

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LeanK6.Ultra
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Copposite
open MonoidalOpposite

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

local notation "𝒞" => RepCat K H

abbrev hopf : HopfAlgebra K H :=
  hopfOfTable b t (cop (read b)) hb (cop_valid b hb hs)

local notation "J" => hopf b hb hs

theorem read_hopf : @Power.Half.read K H ι _ _ (J) b = cop (read b) :=
  read_rebuild b hb _ (cop_valid b hb hs)

abbrev Reps := @RepCat K H _ _ (J)
local notation "𝓓" => Reps b hb hs

def forward : 𝒞ᴹᵒᵖ ⥤ 𝓓 where
  obj X := @RepCat.mk K H _ _ (J) X.unmop.V _ _ X.unmop.ρ
  map f := f.unmop
  map_id _ := rfl
  map_comp _ _ := rfl

def backward : 𝓓 ⥤ 𝒞ᴹᵒᵖ where
  obj X := mop (@RepCat.mk K H _ _ _ (@RepCat.V K H _ _ (J) X)
    (@RepCat.fin K H _ _ (J) X) (@RepCat.dec K H _ _ (J) X) (@RepCat.ρ K H _ _ (J) X))
  map f := MonoidalOpposite.mop f
  map_id _ := rfl
  map_comp _ _ := rfl

def equiv : 𝒞ᴹᵒᵖ ≌ 𝓓 where
  functor := forward b hb hs
  inverse := backward b hb hs
  unitIso := Iso.refl _
  counitIso := Iso.refl _

local notation "F" => forward b hb hs

theorem pair_basis_flip (X Y : 𝒞) (i : ι) (x x' : X.V) (y y' : Y.V) :
    (@Rep.pair K H _ _ (J) X.V Y.V _ _ _ _ X.ρ Y.ρ) (b i) (x,y) (x',y') =
      Rep.pair Y.ρ X.ρ (b i) (y,x) (y',x') := by
  rw [@pair_basis K H ι _ _ (J) _ _ b X.V Y.V _ _ _ _ X.ρ Y.ρ i,
    pair_basis b Y.ρ X.ρ i, read_hopf b hb hs, Finset.sum_comm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    congrArg (comul (read b) i a c • ·) (mul_comm _ _)

def flip (X Y : 𝒞ᴹᵒᵖ) :
    (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) := by
  refine @RepCat.permIso K H _ _ (J) _ _ (Equiv.prodComm X.unmop.V Y.unmop.V) ?_
  change Rep.Hom
    (@Rep.pair K H _ _ (J) X.unmop.V Y.unmop.V _ _ _ _ X.unmop.ρ Y.unmop.ρ)
    (Rep.pair Y.unmop.ρ X.unmop.ρ) (Rep.shift K (Equiv.prodComm X.unmop.V Y.unmop.V))
  apply (mem_arrows b hb _ _ _).mp
  intro i
  refine (Rep.shift_eq (Equiv.prodComm X.unmop.V Y.unmop.V) _ _ ?_).symm
  rintro ⟨x,y⟩ ⟨x',y'⟩
  exact pair_basis_flip b hb hs X.unmop Y.unmop i x x' y y'

def unitIso : 𝟙_ 𝓓 ≅ (F).obj (𝟙_ 𝒞ᴹᵒᵖ) := by
  refine @RepCat.permIso K H _ _ (J) _ _ (Equiv.refl Unit) ?_
  change Rep.Hom (@Rep.unit K H _ _ (J)) (Rep.unit K H) (Rep.shift K (Equiv.refl Unit))
  apply (mem_arrows b hb _ _ _).mp
  intro i
  refine (Rep.shift_eq (Equiv.refl Unit) _ _ ?_).symm
  rintro ⟨⟩ ⟨⟩
  change (@Rep.unit K H _ _ (J)) (b i) () () = Rep.unit K H (b i) () ()
  rw [@Rep.unit_apply K H _ _ (J), Rep.unit_apply]
  change (counit (@Power.Half.read K H ι _ _ (J) b) i • (1 : Matrix Unit Unit K)) () () =
    (counit (read b) i • (1 : Matrix Unit Unit K)) () ()
  rw [read_hopf]
  rfl

end Copposite

end LeanK6.Divisibility.ProductCenter
end
