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
public import LeanK6.Divisibility.DiagonalAction.ActionWords

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open LeanK6.TraceBounds.Stage LeanK6.Ultra LeanK6.PartialTrace
open scoped Kronecker TensorProduct Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5600

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
local notation "K" => Local p

variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) (Local p) H)
  (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (BlockIx d × BlockIx d) (Local p) E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]

local notation "B₀" => diagonal b hb be hbe
local notation "X₀" => input b hb be hbe
local notation "L₀" => operator b hb hs be hbe he

variable (X W : Tag be hbe) (Y : Tag b hb)
    (P : X.V ≃ Y.V × Y.V) (hP : perm (Local p) P ∈ arrows X.act (tagPad be hbe hs he Y).act)
local notation "ι₀" => presentation b hb hs be hbe he X Y P hP

def packing : ∀ k, word (seq X W (k+1)) ≅ X₀ (word (grow Y k)) ⊗ word W
  | 0 => (wordTensor X W).symm ≪≫ (ι₀ ⊗ᵢ Iso.refl (word W))
  | k+1 => (wordTensor X (seq X W (k+1))).symm ≪≫
      (ι₀ ⊗ᵢ packing k) ≪≫
        (α_ (X₀ (word Y)) (X₀ (word (grow Y k))) (word W)).symm ≪≫
          (tensorRight (word W)).mapIso
            (pairTransport b hb hs be hbe he (wordTensor (grow Y k) Y))

def iterate (q : word W ⟶ B₀) : ∀ k, word (seq X W k) ⟶ B₀
  | 0 => q
  | k+1 => (wordTensor X (seq X W k)).inv ≫
      word X ◁ iterate q k ≫ (ι₀).hom ▷ B₀ ≫ L₀ (word Y)

local notation "A₀" => packing b hb hs be hbe he X W Y P hP
local notation "T₀" => iterate b hb hs be hbe he X W Y P hP

theorem iterate_eq (q : word W ⟶ B₀) (k : ℕ) :
    T₀ q (k+1) = (A₀ k).hom ≫ X₀ (word (grow Y k)) ◁ q ≫ L₀ (word (grow Y k)) := by
  induction k with
  | zero =>
    rw [iterate,iterate,packing,Iso.trans_hom,Category.assoc]
    exact congrArg (fun f => (wordTensor X W).inv ≫ f)
      (iteration_start (ι₀).hom q (L₀ (word Y)))
  | succ k ih =>
    rw [iterate,ih,packing]
    simp only [Iso.trans_hom,Category.assoc]
    exact congrArg (fun f => (wordTensor X (seq X W (k+1))).inv ≫ f)
      (iteration_step (ι₀).hom (A₀ k).hom q _ _ _ _
        (operator_pair b hb hs be hbe he (wordTensor (grow Y k) Y)))

omit hd in
theorem wordPacking_mat (Z : Tag b hb) :
    RepCat.mat ((tensorRight (word W)).map
      (pairTransport b hb hs be hbe he (wordTensor Z Y)).hom) =
        Rep.shift K ((Tile.pack Y.V Z.V).prodCongr (Equiv.refl W.V)) := by
  change RepCat.mat (pairTransport b hb hs be hbe he (wordTensor Z Y)).hom ⊗ₖ
    (1 : Matrix W.V W.V K) = _
  rw [pairTransport_mat,← RepCat.shift_refl,RepCat.shift_kron]

omit hd in
theorem packing_mat (k : ℕ) :
    RepCat.mat (A₀ k).hom = Rep.shift K (sail X W Y P k) := by
  induction k with
  | zero =>
    rw [packing,Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Iso.refl_hom,RepCat.mat_comp,
      wordTensor_inv,RepCat.mat_tensor,presentation_mat,RepCat.mat_id]
    change ((Rep.shift K P) ⊗ₖ (1 : Matrix W.V W.V K)) *
      (1 : Matrix (X.V × W.V) (X.V × W.V) K) = _
    rw [Matrix.mul_one,← RepCat.shift_refl,RepCat.shift_kron]
    rfl
  | succ k ih =>
    rw [packing]
    simp only [Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Functor.mapIso_hom,
      RepCat.mat_comp,RepCat.mat_tensor,RepCat.mat_assoc_inv,presentation_mat,ih,wordTensor_inv]
    rw [wordPacking_mat]
    change ((Rep.shift K ((Tile.pack Y.V (grow Y k).V).prodCongr (Equiv.refl W.V)) *
          Rep.shift K (Equiv.prodAssoc (Y.V × Y.V) ((grow Y k).V × (grow Y k).V) W.V).symm) *
      (Rep.shift K P ⊗ₖ Rep.shift K (sail X W Y P k))) *
        (1 : Matrix (X.V × X.V × (seq X W k).V) (X.V × X.V × (seq X W k).V) K) = _
    rw [Matrix.mul_one,RepCat.shift_kron,RepCat.shift_mul_shift,RepCat.shift_mul_shift]
    rfl

theorem iterate_mat (q : word W ⟶ B₀) (k : ℕ) :
    RepCat.mat (T₀ q k) = step X W (Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P))
      (RepCat.mat q) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate,RepCat.mat_comp,wordTensor_inv,RepCat.mat_comp,presented_operator,
      RepCat.mat_whiskerLeft,ih]
    exact Matrix.mul_one _

theorem operator_word :
    RepCat.mat (L₀ (word Y)) = Flag.TensorSlots.State.op (orbit (read b) Y.act) :=
  operator_matrix b hb hs be hbe he Y.act

include hs he hP in
theorem iterate_coordinates (q : Matrix (BlockIx d) W.V (Local p))
    (hq : Flag.TensorSlots.State.good W.act (surface b hb) q) (k : ℕ) :
    front X W (Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P)) q k =
      packet (grow Y k) q * perm K (sail X W Y P k) := by
  let π : word W ⟶ B₀ := morphism be hbe W.act (surface b hb) q hq
  have h := congrArg RepCat.mat (iterate_eq b hb hs be hbe he X W Y P hP π k)
  rw [iterate_mat,RepCat.mat_comp,packing_mat,RepCat.mat_comp,RepCat.mat_whiskerLeft,operator_word] at h
  exact h

end LeanK6.Divisibility.DiagonalAction
end
