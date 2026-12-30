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
public import LeanK6.Divisibility.ProductCategories.ReverseMaps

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

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝒞" => RepCat K H
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "R" => outer b hb be hbe
local notation "O" => ordinary b hb be hbe

abbrev arrangement (X Y : 𝓟) := turn X.left.V X.right.V Y.left.V Y.right.V

abbrev outerMatrix (X : 𝓟) :
    E →ₐ[K] Matrix (X.left.V × X.right.V) (X.left.V × X.right.V) K :=
  (R X).ρ

theorem outerMatrix_act (X : 𝓟) : toAct be hbe (outerMatrix b hb be hbe X) =
    externalAction (toAct b hb X.left.ρ) (toAct b hb X.right.ρ) :=
  rep_act be hbe _

local notation "M" => outerMatrix b hb be hbe

def plainTensorator (X Y : 𝓟) :
    (O).obj X ⊗ (O).obj Y ≅ (O).obj (X.reversed Y) := by
  refine RepCat.permIso (arrangement X Y) ?_
  apply (mem_arrows be hbe _ _ _).mp
  rintro ⟨g,h⟩
  have r := tensor_merge (toAct b hb X.left.ρ).mat (toAct b hb X.right.ρ).mat
    (toAct b hb Y.left.ρ).mat (toAct b hb Y.right.ρ).mat (comul (read b) g) (comul (read b) h)
  let e := arrangement X Y
  change perm K e * (toAct be hbe (Rep.pair (M X) (M Y))).mat (g,h) =
    (toAct be hbe (M ⟨X.left ⊗ Y.left, Y.right ⊗ X.right⟩)).mat (g,h) * perm K e
  rw [toAct_pair, outerMatrix_act, outerMatrix_act, outerMatrix_act]
  change perm K e * combine
    (fun i : ι × ι => (toAct b hb X.left.ρ).mat i.1 ⊗ₖ (toAct b hb X.right.ρ).mat i.2)
    (fun i => (toAct b hb Y.left.ρ).mat i.1 ⊗ₖ (toAct b hb Y.right.ρ).mat i.2)
    (comul (read be) (g,h)) =
      ((toAct b hb (Rep.pair X.left.ρ Y.left.ρ)).mat g ⊗ₖ
        (toAct b hb (Rep.pair Y.right.ρ X.right.ρ)).mat h) * perm K e
  rw [toAct_pair, toAct_pair]
  change _ = (combine (toAct b hb X.left.ρ).mat (toAct b hb Y.left.ρ).mat (comul (read b) g) ⊗ₖ
    combine (toAct b hb Y.right.ρ).mat (toAct b hb X.right.ρ).mat (comul (read b) h)) * perm K e
  rw [he, ← r, Matrix.mul_assoc _ (perm K _) (perm K _), perm_inverse, Matrix.mul_one]
  rfl

def plainUnitor : 𝟙_ 𝓔 ≅ (O).obj Pair.one := by
  refine RepCat.permIso unitPair.symm ?_
  apply (mem_arrows be hbe _ _ _).mp
  rintro ⟨i,j⟩
  have h : M Pair.one (be (i,j)) = Rep.unit K H (b i) ⊗ₖ Rep.unit K H (b j) :=
    outer_basis b hb be hbe Pair.one i j
  change perm K unitPair.symm * Rep.unit K E (be (i,j)) =
    (show Matrix (Unit × Unit) (Unit × Unit) K from M Pair.one (be (i,j))) *
      perm K unitPair.symm
  rw [h]
  rw [Rep.unit_apply, Rep.unit_apply, Rep.unit_apply]
  change perm K unitPair.symm * (counit (read be) (i,j) • (1 : Matrix Unit Unit K)) =
    ((counit (read b) i • (1 : Matrix Unit Unit K)) ⊗ₖ
      (counit (read b) j • (1 : Matrix Unit Unit K))) * perm K unitPair.symm
  rw [he]
  ext ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  rw [perm_mul_entry, mul_perm_entry]
  simp [counit, grid, cop]

def plain : Constraints (O) where
  tensor := Pair.reversed
  unit := Pair.one
  μ := plainTensorator b hb be hbe he
  ε := plainUnitor b hb be hbe he

local notation "P₀" => plain b hb be hbe he

theorem plain_tensor_reversed (X X' Y Y' : 𝓟) (a : X.left ⟶ X'.left) (d : X.right ⟶ X'.right)
    (f : Y.left ⟶ Y'.left) (g : Y.right ⟶ Y'.right) :
    letI := (P₀).structureOn
    Pair.pure X X' a d ⊗ₘ Pair.pure Y Y' f g =
      Pair.pure (X.reversed Y) (X'.reversed Y') (a ⊗ₘ f) (g ⊗ₘ d) := by
  let := (P₀).structureOn
  apply (O).map_injective
  rw [(P₀).tensor_map]
  apply RepCat.hom_ext
  simp only [RepCat.mat_comp, RepCat.mat_tensor]
  erw [outerMap_pure b hb be hbe (X := X) (Y := X') a d,
    outerMap_pure b hb be hbe (X := Y) (Y := Y') f g,
    outerMap_pure b hb be hbe (X := X.reversed Y) (Y := X'.reversed Y') (a ⊗ₘ f) (g ⊗ₘ d)]
  exact turnMul K (RepCat.mat a) (RepCat.mat d) (RepCat.mat f) (RepCat.mat g)

end LeanK6.Divisibility.ProductCenter
end
