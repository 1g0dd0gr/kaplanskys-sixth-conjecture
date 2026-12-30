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

public import LeanK6.ColoredSpheres.RibbonOperators.SeamSimple

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 120000

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators.SeamSimple
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open Module Coalgebra HopfAlgebra TensorProduct
open scoped Classical

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

variable (V W : Label k J)

abbrev Pieces := ∀ i, copies e V i → invSpace (pair (simple e i) W.act)

def slice (i : Fin n) (a : copies e V i) :
    invSpace (pair V.act W.act) →ₗ[k] invSpace (pair (simple e i) W.act) :=
  onInv _ _ _ (lift_left _ _ W.act _ (project_equiv e V i a))

def insert (i : Fin n) (a : copies e V i) :
    invSpace (pair (simple e i) W.act) →ₗ[k] invSpace (pair V.act W.act) :=
  onInv _ _ _ (lift_left _ _ W.act _ (columns e V i a).property)

theorem sew_slice (z : invSpace (pair V.act W.act)) :
    ∑ i, ∑ a, insert e V W i a (slice e V W i a z) = z := by
  have h (u : V.X ⊗[k] W.X) :
      ∑ i, ∑ a, (columns e V i a).val.rTensor W.X ((project e V i a).rTensor W.X u) = u := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul,← TensorProduct.sum_tmul,resolution]
  apply Subtype.ext
  simp only [Submodule.coe_sum]
  exact h z.val

theorem slice_insert (i : Fin n) (a b : copies e V i)
    (z : invSpace (pair (simple e i) W.act)) :
    slice e V W i a (insert e V W i b z) = if b = a then z else 0 := by
  have h (u : (Fin (d i) → k) ⊗[k] W.X) :
      (project e V i a).rTensor W.X ((columns e V i b).val.rTensor W.X u) =
        if b = a then u else 0 := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,map_add,hx,hy]
      split <;> simp
    | tmul x y =>
      rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,project_column]
      split <;> simp
  apply Subtype.ext
  rw [apply_ite Subtype.val]
  exact h z.val

theorem slice_other (i l : Fin n) (h : l ≠ i) (a : copies e V i) (b : copies e V l)
    (z : invSpace (pair (simple e l) W.act)) :
    slice e V W i a (insert e V W l b z) = 0 := by
  have f (u : (Fin (d l) → k) ⊗[k] W.X) :
      (project e V i a).rTensor W.X ((columns e V l b).val.rTensor W.X u) = 0 := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
    | tmul x y => rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        project_other e V i l h,TensorProduct.zero_tmul]
  exact Subtype.ext (f z.val)

def cut : invSpace (pair V.act W.act) ≃ₗ[k] Pieces e V W where
  toFun z i a := slice e V W i a z
  map_add' x y := by funext i a; exact map_add _ x y
  map_smul' t y := by funext i a; exact map_smul _ t y
  invFun z := ∑ i, ∑ a, insert e V W i a (z i a)
  left_inv := sew_slice e V W
  right_inv z := by
    funext i a
    change slice e V W i a (∑ l, ∑ b, insert e V W l b (z l b)) = z i a
    rw [map_sum,Finset.sum_eq_single i]
    · simp only [map_sum,slice_insert,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    · intro l _ h
      simp only [map_sum,slice_other e V W i l h,Finset.sum_const_zero]
    · simp

theorem cut_val (z : invSpace (pair V.act W.act)) (i : Fin n) (a : copies e V i) :
    (cut e V W z i a).val = (project e V i a).rTensor W.X z.val := rfl

theorem sew_val (z : Pieces e V W) : ((cut e V W).symm z).val =
    ∑ i, ∑ a, (columns e V i a).val.rTensor W.X (z i a).val := by
  change (∑ i, ∑ a, insert e V W i a (z i a)).val = _
  simp only [Submodule.coe_sum,insert,onInv_val]

end LeanK6.ColoredSpheres.Braid.RibbonOperators.SeamSimple
end
