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

public import LeanK6.ColoredSpheres.RibbonOperators.Scale

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Each color survives a fiber of positive content -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

open DirectSum
variable {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "α" => fun p => Label.act (wordOf C p)

open LeanK6.PeriodMaps.FourFaces
local notation "B" => DiskAlg C T
def atom (i : I) : (C i).X →ₗ[k] B :=
  (single C T [i]).comp ((TensorProduct.mk k (C i).X k).flip 1)

theorem atom_apply (i : I) (x : (C i).X) :
    atom C T i x = single C T [i] (x ⊗ₜ[k] (1:k)) := rfl

theorem atom_equiv (i : I) : Equivariant (C i).act (diskAct C T) (atom C T i) := by
  intro g x
  rw [atom_apply,atom_apply,diskAct_single]
  change single C T [i] ((C i).act g x ⊗ₜ[k] (1:k)) =
    single C T [i] (pair (C i).act trivial g (x ⊗ₜ[k] (1:k)))
  congr 1
  let r := ℛ k g
  have h := congrArg (acts (C i).act x) (LeanK6.TraceBounds.Diagonal.right_counit r)
  simp only [map_sum,map_smul,acts_apply] at h
  rw [pair_apply _ _ r,← h]
  simp only [TensorProduct.sum_tmul,TensorProduct.smul_tmul,trivial_apply,smul_eq_mul,mul_one]

theorem atom_mul (i : I) (x : (C i).X) (p : List I) (y : U p) :
    atom C T i x * single C T p y = single C T (i::p) (x ⊗ₜ[k] y) := by
  rw [atom_apply,single_mul,join_cons,join_nil,one_smul]; rfl

variable [Fintype I] {A : Type*} [Ring A] [Algebra k A]

theorem atom_scale (t : I → k) (i : I) (x : (C i).X) :
    scale C T t (atom C T i x) = t i • atom C T i x := by
  rw [atom_apply,scale_single]
  have hw : weight t (tally [i]) = t i := by
    unfold weight
    rw [Finset.prod_eq_single i]
    · simp [tally]
    · intro j _ h
      simp [tally,Ne.symm h,h]
    · simp
  rw [hw]

theorem atom_ext (f g : B →ₐ[k] A)
    (h : ∀ i x, f (atom C T i x) = g (atom C T i x)) : f = g := by
  apply AlgHom.toLinearMap_injective
  apply disk_ext
  intro p x
  change f (single C T p x) = g (single C T p x)
  induction p with
  | nil => rw [single_empty,AlgHom.commutes,AlgHom.commutes]
  | cons i p ih =>
    change (C i).X ⊗[k] (U p) at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y => rw [← atom_mul,map_mul,map_mul,h,ih]

theorem survive (q : B →ₐ[k] A) {x : B} (hx : q x ≠ 0)
    (v : I → ℕ) (hp : ∀ i, 0 < v i)
    (hw : ∀ t, scale C T t x = weight t v • x) (i : I) :
    ∃ z, q (atom C T i z) ≠ 0 := by
  by_contra! h
  let t := fun j => if j = i then (0:k) else 1
  have hf : q.comp (scale C T t) = q := by
    apply atom_ext
    intro j y
    rw [AlgHom.comp_apply,atom_scale,map_smul]
    by_cases hh : j = i
    · subst j; rw [h,smul_zero]
    · simp [t,hh]
  have hz : weight t v = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [t,zero_pow (hp i).ne'])
  apply hx
  have he := DFunLike.congr_fun hf x
  rw [AlgHom.comp_apply,hw,hz,zero_smul,map_zero] at he
  exact he.symm

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


