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

public import LeanK6.TensorNorms.Filtrations.Walk
public import LeanK6.TensorNorms.Filtrations.Cover

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

/-!
# Stability under the half-braiding

Use the crossing of §6.1 and its inverse given by the opposite antipode. The remaining
tensor word may be the first factor. Naturality applies to intertwiners on the second
factor. Conjugation transports linear operators on the first.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
namespace LeanK6.Flag.TensorSlots.Cross
open LeanK6.Power.Half Matrix Module
open scoped TensorProduct Kronecker
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
    {t : LeanK6.GroundField.Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {s : ι → ι → K}
    {Z V W : Type} [Fintype Z] [Fintype V] [Fintype W]
    [DecidableEq Z] [DecidableEq V] [DecidableEq W]

variable (A : Coaction x Z) (hs : ReverseLaw t x s)
    (B : Action t K V) (C : Action t K W)

def matrixIso (hs : ReverseLaw t x s) (B : Action t K V) :
    (Z × V → K) ≃ₗ[K] (V × Z → K) := by
  refine LinearEquiv.ofLinearMap (cross A B).mulVecLin (inverseCross A B s).mulVecLin ?_ ?_
  · rw [← Matrix.mulVecLin_mul,inverse_right A B hs,Matrix.mulVecLin_one]
  · rw [← Matrix.mulVecLin_mul,inverse_left A B hs,Matrix.mulVecLin_one]

def braid (hs : ReverseLaw t x s) (B : Action t K V) :
    (Z → K) ⊗[K] (V → K) ≃ₗ[K] (V → K) ⊗[K] (Z → K) :=
  (coord K Z V).trans ((matrixIso A hs B).trans (coord K V Z).symm)

theorem braid_tmul (z : Z → K) (v : V → K) :
    braid A hs B (z ⊗ₜ[K] v) = ∑ h, (B.mat h).mulVecLin v ⊗ₜ[K] (A.mat h).mulVecLin z := by
  apply (coord K V Z).injective
  unfold braid
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change (cross A B).mulVecLin (coord K Z V (z ⊗ₜ[K] v)) = _
  rw [map_sum]
  ext ⟨i,j⟩
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    cross,Matrix.of_apply,coord_tmul,Finset.sum_apply,Finset.sum_mul]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

def Linear (f : (V → K) →ₗ[K] (W → K)) : Prop :=
  ∀ h, f.comp (B.mat h).mulVecLin = (C.mat h).mulVecLin.comp f

theorem natural {f : (V → K) →ₗ[K] (W → K)} (hf : Linear B C f)
    (z : (Z → K) ⊗[K] (V → K)) :
    braid A hs C (f.lTensor _ z) = f.rTensor _ (braid A hs B z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | tmul z v =>
    rw [LinearMap.lTensor_tmul,braid_tmul,braid_tmul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul]
    exact congrArg (fun y => y ⊗ₜ[K] (A.mat i).mulVecLin z)
      (LinearMap.congr_fun (hf i) v).symm

def rawLeft (K Z V : Type) [Field K] : Slot K (Z → K) ((V → K) ⊗[K] (Z → K)) :=
  (Slot.idSlot K (Z → K)).addLeft (V → K)
def rawRight (K Z V : Type) [Field K] : Slot K (Z → K) ((Z → K) ⊗[K] (V → K)) :=
  (Slot.idSlot K (Z → K)).addRight (V → K)

/-- Applied to the quotient q, this is exactly Letter.descend. -/
theorem quotient {f : (V → K) →ₗ[K] (W → K)} (hf : Linear B C f) :
    ((rawLeft K Z V).rotate (braid A hs B)).Descends (f.lTensor (Z → K)) := by
  intro m
  refine ⟨((rawLeft K Z W).rotate (braid A hs C)).op m,?_⟩
  apply LinearMap.ext
  intro z
  apply (braid A hs C).injective
  rw [LinearMap.comp_apply,LinearMap.comp_apply,natural A hs B C hf,Slot.rotate_apply,
    Slot.rotate_apply,natural A hs B C hf]
  change f.rTensor (Z → K) (m.lTensor _ _) = m.lTensor _ (f.rTensor _ _)
  simp only [LinearMap.rTensor,LinearMap.lTensor,TensorProduct.map_map,
    LinearMap.comp_id,LinearMap.id_comp]

theorem backwards {f : (V → K) →ₗ[K] (W → K)} (hf : Linear B C f)
    (z : (V → K) ⊗[K] (Z → K)) :
    (braid A hs C).symm (f.rTensor _ z) = f.lTensor _ ((braid A hs B).symm z) := by
  apply (braid A hs C).injective
  rw [LinearEquiv.apply_symm_apply,natural A hs B C hf,LinearEquiv.apply_symm_apply]

/-- Applied to the image of q* or the active Ξ summand. -/
theorem inclusion {f : (V → K) →ₗ[K] (W → K)} (hf : Linear B C f) (m : End K (Z → K))
    (z : (V → K) ⊗[K] (Z → K)) :
    ((rawRight K Z W).rotate (braid A hs C).symm).op m (f.rTensor _ z) =
    f.rTensor _ (((rawRight K Z V).rotate (braid A hs B).symm).op m z) := by
  apply (braid A hs C).symm.injective
  rw [Slot.rotate_apply,backwards A hs B C hf,backwards A hs B C hf,Slot.rotate_apply]
  change m.rTensor (W → K) (f.lTensor _ _) = f.lTensor _ (m.rTensor _ _)
  simp only [LinearMap.rTensor,LinearMap.lTensor,TensorProduct.map_map,
    LinearMap.comp_id,LinearMap.id_comp]

theorem preserves {f : (V → K) →ₗ[K] (W → K)} (hf : Linear B C f) :
    ((rawRight K Z W).rotate (braid A hs C).symm).Preserves (f.rTensor (Z → K)) :=
  fun m => ⟨((rawRight K Z V).rotate (braid A hs B).symm).op m,
    LinearMap.ext (inclusion A hs B C hf m)⟩

end LeanK6.Flag.TensorSlots.Cross

end

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
namespace LeanK6.Flag.TensorSlots.State
open LeanK6.Power.Half LeanK6.PartialTrace Matrix Module
open LeanK6.TraceBounds.Center LeanK6.GroundField
open scoped TensorProduct

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
    {X Z W B : Type} [Fintype X] [Fintype Z] [Fintype W] [Fintype B]
    [DecidableEq X] [DecidableEq Z] [DecidableEq W] [DecidableEq B]
    (A : Action t K X) (C : Action t K B) (D : Action t K W)
    {L : X → Matrix B B K} {p : Matrix B W K}

omit [DecidableEq ι] in
theorem transpose (hp : good D C p) : good (dual b hb C) (dual b hb D) pᵀ := by
  intro h
  rw [dual_entry,dual_entry,← Matrix.transpose_mul,← Matrix.transpose_mul]
  unfold good at hp
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,hp]

end LeanK6.Flag.TensorSlots.State

end

/-!
# Coordinates of the uncut suffixes

Both the tensor and direct-sum coordinates of the subquotients are
expressed in the Yetter–Drinfeld words of §6.1, with letters `Double.Letter`.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4400
namespace LeanK6.Flag.TensorSlots.Layout
open LeanK6.Power.Half LeanK6.PartialTrace Module LeanK6.GroundField
open scoped TensorProduct
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Double.Letter.{0} t (read b))

local notation "𝟙" => Double.Letter.empty b hb (read_valid b hb)
local notation "pair" => Double.Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P

def power :
    ℕ → Double.Letter.{0} t (read b)
  | 0 => 𝟙
  | i+1 => pair (pair P Q) (power i)

def xi
    (n : ℕ) : Double.Letter.{0} t (read b) :=
  State.sumWord (fun i : Fin n => power b hb hs P i.val)

def left : ℕ → Double.Letter.{0} t (read b)
  | 0 => 𝟙
  | m+1 => pair P (left m)

def right
    (n : ℕ) : ℕ → Double.Letter.{0} t (read b)
  | 0 => 𝟙
  | m+1 => pair (pair (right n m) Q) (xi b hb hs P n)

variable (d : Inclusion K) (e : d.V ≃ₗ[K] (P.V × P.V → K))

include e in
def powerChart :
    ∀ i : ℕ, (d.power i).V ≃ₗ[K] ((power b hb hs P i).V → K)
  | 0 => (LinearEquiv.funUnique PUnit K K).symm
  | i+1 => (TensorProduct.congr e (powerChart i)).trans
    (Cross.coord K (P.V × P.V) (power b hb hs P i).V)


end LeanK6.Flag.TensorSlots.Layout

end
