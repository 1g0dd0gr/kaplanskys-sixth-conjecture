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

public import LeanK6.ColoredSpheres.RibbonOperators.Dual
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 5300
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4800

/-! §5.1. Explicit matrix-unit columns decompose an arbitrary module over
the split algebra and compute the ordinary trace on its multiplicity spaces. -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d) (i : Fin n)
variable {Y : Type*} [AddCommGroup Y] [Module k Y] (b : J →ₐ[k] Module.End k Y)

local notation "X" => Fin (d i) → k
def intertwinerSpace : Submodule k (X →ₗ[k] Y) where
  carrier := {f | Equivariant (simple e i) b f}
  zero_mem' := by intro g x; simp
  add_mem' := by
    intro f g hf hg t x
    simp only [LinearMap.add_apply, map_add, hf t x, hg t x]
  smul_mem' := by
    intro c f hf t x
    simp only [LinearMap.smul_apply, map_smul, hf t x]

variable (j : Fin (d i))
local notation "M" => intertwinerSpace e i b

def evaluateIntertwiner : M →ₗ[k] Y where
  toFun f := f.val (Pi.single j 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def intertwinerColumn : Y →ₗ[k] M where
  toFun y := ⟨(LinearMap.applyₗ y).comp (b.toLinearMap.comp (coord e i j)), by
    intro g x
    change b (coord e i j (simple e i g x)) y = b g (b (coord e i j x) y)
    rw [coord_equiv, map_mul]
    rfl⟩
  map_add' y z := Subtype.ext (LinearMap.ext fun x => map_add (b (coord e i j x)) y z)
  map_smul' c y := Subtype.ext (LinearMap.ext fun x => map_smul (b (coord e i j x)) c y)

theorem coord_read (x : X) :
    simple e i (coord e i j x) (Pi.single j 1) = x := by
  change (e (coord e i j x) i).mulVec (Pi.single j 1) = x
  rw [coord_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  funext a
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.single_apply]

theorem column_eval :
    Function.LeftInverse (intertwinerColumn e i b j) (evaluateIntertwiner e i b j) := by
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change b (coord e i j x) (f.val (Pi.single j 1)) = f.val x
  rw [← f.property _ _, coord_read]

theorem eval_column (y : Y) :
    evaluateIntertwiner e i b j (intertwinerColumn e i b j y) =
      b (coord e i j (Pi.single j 1)) y := rfl

theorem eval_sum (y : Y) :
    (∑ i, ∑ j, evaluateIntertwiner e i b j (intertwinerColumn e i b j y)) = y := by
  simp only [eval_column]
  have h := congrArg (fun z => b z y) (coord_sum e)
  simpa only [map_sum, LinearMap.sum_apply, map_one, one_apply_eq_self] using h

variable [FiniteDimensional k Y]

theorem trace_on_multiplicity_spaces (v : Module.End k Y)
    (u : ∀ i, Module.End k (intertwinerSpace e i b))
    (h : ∀ i (f : intertwinerSpace e i b) (x : Fin (d i) → k),
      v (f.val x) = (u i f).val x) :
    LinearMap.trace k Y v = ∑ i, (d i : k) * LinearMap.trace k _ (u i) := by
  let a := fun i => evaluateIntertwiner e i b
  let r := fun i => intertwinerColumn e i b
  have dec : v = ∑ i, ∑ j, (a i j).comp ((u i).comp (r i j)) := by
    apply LinearMap.ext
    intro y
    calc
      v y = v (∑ i, ∑ j, a i j (r i j y)) := congrArg v (eval_sum e b y).symm
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, LinearMap.comp_apply]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => h i (r i j y) (Pi.single j 1)
  rw [dec, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have step (j : Fin (d i)) :
      LinearMap.trace k Y ((a i j).comp ((u i).comp (r i j))) =
        LinearMap.trace k _ (u i) := by
    rw [LinearMap.trace_comp_comm' ((u i).comp (r i j)) (a i j)]
    apply congrArg (LinearMap.trace k _)
    apply LinearMap.ext
    intro f
    exact congrArg (u i) (column_eval e i b j f)
  simp only [map_sum, step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
