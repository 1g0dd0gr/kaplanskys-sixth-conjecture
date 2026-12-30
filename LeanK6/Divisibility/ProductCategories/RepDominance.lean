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
public import LeanK6.Divisibility.ProductCategories.RepSquare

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
open scoped TensorProduct

theorem erasePairDominant {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
    (h : Dominant (General.F K H)) (X : Pair K (RepCat K H)) :
    ∃ W, Nonempty (Retract X ((erasePairs K H).obj W)) := by
  obtain ⟨Y,⟨hy⟩⟩ := h X.left
  obtain ⟨Z,⟨hz⟩⟩ := h X.right
  let W : Pair K (Center (RepCat K H)) := ⟨Y, Z⟩
  refine ⟨W,⟨⟨hy.i ⊗ₜ[K] hz.i, hy.r ⊗ₜ[K] hz.r, ?_⟩⟩⟩
  change Pair.compose X ((erasePairs K H).obj W) X (hy.i ⊗ₜ[K] hz.i) (hy.r ⊗ₜ[K] hz.r) = _
  rw [Pair.compose_pure, hy.retract, hz.retract]
  rfl

def sumRetract {C : Type 1} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
    {ι : Type} [Fintype ι] (Y Z : ι → C) (r : ∀ i, Retract (Y i) (Z i)) :
    Retract (⨁ Y) (⨁ Z) where
  i := biproduct.map (fun i => (r i).i)
  r := biproduct.map (fun i => (r i).r)
  retract := by
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, (r i).retract,
      Category.comp_id, Category.id_comp]

theorem matDominant {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] (J : C ⥤ D) [J.Additive]
    (h : ∀ X : D, ∃ Y, Nonempty (Retract X (J.obj Y))) (M : Mat_ D) :
    ∃ N : Mat_ C, Nonempty (Retract M (J.mapMat_.obj N)) := by
  choose Y hY using fun i => h (M.X i)
  let N : Mat_ C := ⟨M.ι, Y⟩
  let T := J.mapMat_.obj N
  let r : ∀ i, Retract ((Mat_.embedding D).obj (M.X i)) ((Mat_.embedding D).obj (T.X i)) :=
    fun i => (Classical.choice (hY i)).map (Mat_.embedding D)
  exact ⟨N,⟨((Retract.ofIso (Mat_.isoBiproductEmbedding M)).trans
    (sumRetract _ _ r)).trans (Retract.ofIso (Mat_.isoBiproductEmbedding T).symm)⟩⟩

open LeanK6.Ultra

variable {p : ℕ} [Fact p.Prime] {H E : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (BlockIx d × BlockIx d) (Local p) E)
  (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝓔" => RepCat K E

include b hb hs be hbe he hse in
theorem productDominant : Dominant (General.F K E) := by
  have hd := General.dominant b hb hs (RepBlocks.algebraEquivalence b hb)
  let eqE := ordinaryEquivalence b hb be hbe
  let eqL := centerEquivalence b hb hs be hbe he hse
  let sq := productForgetSquare b hb hs be hbe he hse
  intro z
  obtain ⟨x,⟨p⟩⟩ := matDominant (erasePairs K H) (erasePairDominant hd) (eqE.inverse.obj z)
  let r := ((Retract.ofIso (eqE.counitIso.app z).symm).trans
    (p.map eqE.functor)).trans (Retract.ofIso (sq.app x).symm)
  exact ⟨eqL.functor.obj x,⟨r⟩⟩

end LeanK6.Divisibility.ProductCenter
end
