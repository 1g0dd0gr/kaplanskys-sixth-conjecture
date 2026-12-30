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

public import LeanK6.Divisibility.TensorProducts.Table
public import LeanK6.Divisibility.TensorProducts.SplitTensor
public import LeanK6.TensorNorms.Filtrations.Letter

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Reindexing the exterior algebra into one ordinary split table. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField Module
set_option maxHeartbeats 420000
variable {n : ℕ} (d : Fin n → ℕ)

def doubleBlock (a : Fin n × Fin n) :=
  (Fin (d a.1) × Fin (d a.1)) × (Fin (d a.2) × Fin (d a.2))

def splitIndex : (Σ a, doubleBlock d a) ≃ BlockIx d × BlockIx d where
  toFun a := (⟨a.1.1,a.2.1⟩,⟨a.1.2,a.2.2⟩)
  invFun x := ⟨(x.1.1,x.2.1),(x.1.2,x.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def splitPair (X Y : Type) : ((X × Y) × (X × Y)) ≃ ((X × X) × (Y × Y)) where
  toFun a := ((a.1.1,a.2.1),(a.1.2,a.2.2))
  invFun a := ((a.1.1,a.2.1),(a.1.2,a.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev unprod := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm
abbrev splitCoord (i : Fin (n*n)) : Fin (tensorSizes d d i) ≃
    Fin (d (unprod i).1) × Fin (d (unprod i).2) := finProdFinEquiv.symm

def cellEquiv : BlockIx (tensorSizes d d) ≃ BlockIx d × BlockIx d :=
  (Equiv.sigmaCongr unprod (β₁:=fun i => Fin (tensorSizes d d i) × Fin (tensorSizes d d i))
    (β₂:=doubleBlock d) fun i =>
      ((splitCoord d i).prodCongr (splitCoord d i)).trans (splitPair _ _)).trans (splitIndex d)

theorem unitCoeff_eq (a : BlockIx (tensorSizes d d)) :
    (matrixTable (tensorSizes d d)).unitCoeff a =
    (times (matrixTable d) (matrixTable d)).unitCoeff (cellEquiv d a) := by
  obtain ⟨i,s,t⟩ := a
  change (if s = t then 1 else 0 : ℕ) =
    (if (splitCoord d i s).1 = (splitCoord d i t).1 then 1 else 0) *
      (if (splitCoord d i s).2 = (splitCoord d i t).2 then 1 else 0)
  simp only [← (splitCoord d i).injective.eq_iff (a:=s) (b:=t), Prod.ext_iff]
  split_ifs <;> first | rfl | tauto

theorem bad_index (a b c : BlockIx (tensorSizes d d)) (h : ¬ (a.1=b.1 ∧ b.1=c.1)) :
    (times (matrixTable d) (matrixTable d)).mulCoeff (cellEquiv d a) (cellEquiv d b)
      (cellEquiv d c) = 0 := by
  simp only [times,matrixTable]
  split_ifs with h₁ h₂
  · exact (h ⟨unprod.injective (Prod.ext h₁.1 h₂.1),
      unprod.injective (Prod.ext h₁.2.1 h₂.2.1)⟩).elim
  all_goals simp

theorem mulCoeff_eq (a b c : BlockIx (tensorSizes d d)) :
    (matrixTable (tensorSizes d d)).mulCoeff a b c =
    (times (matrixTable d) (matrixTable d)).mulCoeff (cellEquiv d a) (cellEquiv d b)
      (cellEquiv d c) := by
  by_cases h : a.1=b.1 ∧ b.1=c.1
  · rcases a with ⟨i,r,s⟩
    rcases b with ⟨j,u,v⟩
    rcases c with ⟨k,w,z⟩
    change i = j ∧ j = k at h
    obtain ⟨rfl,rfl⟩ := h
    let f := splitCoord d i
    change (if i=i ∧ i=i ∧ s.val = u.val ∧ r.val = w.val ∧ v.val = z.val then 1 else 0 : ℕ) =
      (if (unprod i).1 = (unprod i).1 ∧ (unprod i).1 = (unprod i).1 ∧
         (f s).1.val = (f u).1.val ∧ (f r).1.val = (f w).1.val ∧ (f v).1.val = (f z).1.val then 1 else 0) *
      (if (unprod i).2 = (unprod i).2 ∧ (unprod i).2 = (unprod i).2 ∧
         (f s).2.val = (f u).2.val ∧ (f r).2.val = (f w).2.val ∧ (f v).2.val = (f z).2.val then 1 else 0)
    simp only [true_and,Fin.val_inj]
    have e (x y : Fin (tensorSizes d d i)) : x = y ↔ (f x).1 = (f y).1 ∧ (f x).2 = (f y).2 :=
      f.injective.eq_iff.symm.trans Prod.ext_iff
    simp only [e s u,e r w,e v z]
    split_ifs <;> first | rfl | tauto
  · rw [bad_index d _ _ _ h]
    exact ite_eq_right (fun H => h ⟨H.1,H.2.1⟩)

theorem reindex_fits {K H : Type} [Field K] [Ring H] [Algebra K H]
    (be : Basis (BlockIx d × BlockIx d) K H)
    (hbe : Fits be (times (matrixTable d) (matrixTable d))) :
    Fits (be.reindex (cellEquiv d).symm) (matrixTable (tensorSizes d d)) := by
  have eq (i : BlockIx (tensorSizes d d)) (z : H) :
      (be.reindex (cellEquiv d).symm).coord i z = be.coord (cellEquiv d i) z :=
    be.repr_reindex_apply _ _ _
  constructor
  · intro i
    rw [eq,hbe.1,unitCoeff_eq]
  · intro i j k
    rw [eq,Basis.reindex_apply,Basis.reindex_apply,Equiv.symm_symm,hbe.2,mulCoeff_eq]

end LeanK6.TraceBounds.External
