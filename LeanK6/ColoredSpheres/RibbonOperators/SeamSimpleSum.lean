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

public import LeanK6.Rigidity.SphereComparisons.Multiplicity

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
variable (V : Label k J)

abbrev copies (i : Fin n) := Fin (finrank k (intertwinerSpace e i V.act))

abbrev Blocks := ∀ i : Fin n, copies e V i → Fin (d i) → k

def columns (i : Fin n) : Basis (copies e V i) k (intertwinerSpace e i V.act) :=
  finBasis k (intertwinerSpace e i V.act)

def separate : V.X →ₗ[k] Blocks e V where
  toFun y i a j := (columns e V i).repr (intertwinerColumn e i V.act j y) a
  map_add' x y := by
    funext i a j
    simp [map_add]
  map_smul' t y := by
    funext i a j
    simp [map_smul]

def assemble : Blocks e V →ₗ[k] V.X where
  toFun z := ∑ i, ∑ a, (columns e V i a).val (z i a)
  map_add' x y := by
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' t y := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

theorem separate_apply (y : V.X) (i : Fin n) (a : copies e V i) (j : Fin (d i)) :
    separate e V y i a j = (columns e V i).repr (intertwinerColumn e i V.act j y) a := rfl

theorem assemble_apply (z : Blocks e V) :
    assemble e V z = ∑ i, ∑ a, (columns e V i a).val (z i a) := rfl

theorem expand (i : Fin n) (f : intertwinerSpace e i V.act) (x : Fin (d i) → k) :
    f.val x = ∑ j, x j • evaluateIntertwiner e i V.act j f := by
  have h : (∑ j, x j • Pi.single j (1 : k)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg f.val h.symm).trans (by rw [map_sum]; simp only [map_smul]; rfl)

theorem assemble_separate (y : V.X) : assemble e V (separate e V y) = y := by
  rw [assemble_apply]
  refine Eq.trans ?_ (eval_sum e V.act y)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [expand e V i,separate_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (columns e V i).sum_repr (intertwinerColumn e i V.act j y)
  simpa only [map_sum,map_smul] using congrArg (evaluateIntertwiner e i V.act j) h

theorem own_column (i : Fin n) (j : Fin (d i)) (f : intertwinerSpace e i V.act)
    (x : Fin (d i) → k) :
    intertwinerColumn e i V.act j (f.val x) = x j • f := by
  have h (z : Fin (d i) → k) : simple e i (coord e i j z) x = x j • z := by
    change (e (coord e i j z) i).mulVec x = _
    rw [coord_apply,AlgEquiv.apply_symm_apply,Pi.single_eq_same]
    funext a
    simp [Matrix.mulVec,Matrix.vecMulVec_apply,dotProduct,Pi.single_apply,mul_comm]
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change V.act (coord e i j z) (f.val x) = x j • f.val z
  rw [← f.property,h,map_smul]

theorem other_column (i l : Fin n) (h : l ≠ i) (j : Fin (d i))
    (f : intertwinerSpace e l V.act) (x : Fin (d l) → k) :
    intertwinerColumn e i V.act j (f.val x) = 0 := by
  have g (z : Fin (d i) → k) : simple e l (coord e i j z) x = 0 := by
    change (e (coord e i j z) l).mulVec x = _
    rw [coord_apply,AlgEquiv.apply_symm_apply,Pi.single_eq_of_ne h,Matrix.zero_mulVec]
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change V.act (coord e i j z) (f.val x) = 0
  rw [← f.property,g,map_zero]

theorem separate_assemble (z : Blocks e V) : separate e V (assemble e V z) = z := by
  funext i a j
  rw [separate_apply,assemble_apply,map_sum,Finset.sum_eq_single i]
  · simp [map_sum,own_column,Finsupp.single_apply,Basis.repr_self]
  · intro l _ h
    simp only [map_sum,other_column e V i l h,Finset.sum_const_zero]
  · simp

def decomp : V.X ≃ₗ[k] Blocks e V where
  toLinearMap := separate e V
  invFun := assemble e V
  left_inv := assemble_separate e V
  right_inv := separate_assemble e V

theorem decomp_symm (z : Blocks e V) :
    (decomp e V).symm z = ∑ i, ∑ a, (columns e V i a).val (z i a) := rfl

theorem decomp_action (g : J) (y : V.X) (i : Fin n) (a : copies e V i) :
    decomp e V (V.act g y) i a = simple e i g (decomp e V y i a) := by
  have t : V.act g y = (decomp e V).symm (fun l b => simple e l g (decomp e V y l b)) := by
    calc
      _ = V.act g ((decomp e V).symm (decomp e V y)) := by rw [LinearEquiv.symm_apply_apply]
      _ = _ := by
        rw [decomp_symm,decomp_symm]
        simp only [map_sum]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ =>
          ((columns e V l b).property g _).symm
  rw [t,LinearEquiv.apply_symm_apply]

def project (i : Fin n) (a : copies e V i) : V.X →ₗ[k] (Fin (d i) → k) where
  toFun y := decomp e V y i a
  map_add' x y := by simp
  map_smul' t y := by simp

theorem project_equiv (i : Fin n) (a : copies e V i) :
    Equivariant V.act (simple e i) (project e V i a) :=
  fun g y => decomp_action e V g y i a

theorem resolution (y : V.X) :
    ∑ i, ∑ a, (columns e V i a).val (project e V i a y) = y :=
  (decomp e V).symm_apply_apply y

theorem project_column (i : Fin n) (a b : copies e V i) (x : Fin (d i) → k) :
    project e V i a ((columns e V i b).val x) = if b = a then x else 0 := by
  funext j
  change separate e V _ i a j = _
  rw [separate_apply,own_column]
  split <;> simp_all

theorem project_other (i l : Fin n) (h : l ≠ i) (a : copies e V i)
    (b : copies e V l) (x : Fin (d l) → k) :
    project e V i a ((columns e V l b).val x) = 0 := by
  funext j
  change separate e V _ i a j = _
  rw [separate_apply,other_column e V i l h]
  simp

end LeanK6.ColoredSpheres.Braid.RibbonOperators.SeamSimple
end
