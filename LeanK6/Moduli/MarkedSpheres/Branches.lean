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

public import LeanK6.Moduli.MarkedSpheres.Derivatives

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree.Axis

open Distance
open scoped TensorProduct
variable {C : Tree m} {V : C.Node} (A B : Axis V)
variable [NeZero r] {x : Stable m r}

theorem same_origin :
    C.point (C.parent V).val A.i = C.point (C.parent V).val B.i :=
  C.constant V.val.property (C.parent V).property (C.parent_above V) A.below.left B.below.left

theorem deriv_product :
    deriv (reframe (some A.i) A.high B.high (C.point (C.parent V).val)) 0 *
      deriv (reframe none A.low B.low (C.point V.val.val)) 0 =
        A.change B C.classOf := by
  have f := tangent_derivative (A:=A.high) (B:=B.high) (some A.i) A.above B.above
  have g := tangent_derivative (A:=A.low) (B:=B.low) none A.below B.below
  rw [f.deriv,g.deriv,change,mul_comm]
  rfl

theorem root_deriv_product (e : forget x = C.classOf) :
    A.changeRoot B x ^ r =
      deriv (reframe (some A.i) A.high B.high (C.point (C.parent V).val)) 0 *
        deriv (reframe none A.low B.low (C.point V.val.val)) 0 := by
  have h : forget x ∈ C.locus := e.symm ▸ C.locus_self
  rw [A.change_power B rfl h h,e,A.deriv_product B]

theorem tensor_rule (x : Stable m r) (z w : ℂ) :
    TensorProduct.lid ℂ ℂ
      ((tangentRoot (some A.i) A.high B.high x * z) ⊗ₜ[ℂ] (tangentRoot none A.low B.low x * w)) =
      A.changeRoot B x * TensorProduct.lid ℂ ℂ (z ⊗ₜ[ℂ] w) := by
  rw [TensorProduct.lid_tmul,TensorProduct.lid_tmul,smul_eq_mul,smul_eq_mul,changeRoot]
  simp only [tangentRoot,Option.elim_none,Option.elim_some]
  ac_rfl

theorem tensor_map (x : Stable m r) (t : TensorProduct ℂ ℂ ℂ) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map
      (LinearMap.mul ℂ ℂ (tangentRoot (some A.i) A.high B.high x))
      (LinearMap.mul ℂ ℂ (tangentRoot none A.low B.low x)) t) =
      A.changeRoot B x * TensorProduct.lid ℂ ℂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul z w =>
    rw [TensorProduct.map_tmul]
    exact A.tensor_rule B x z w
  | add a b ha hb => rw [map_add,map_add,map_add,mul_add,ha,hb]

theorem local_equation (p : Fin m → ℂ) (z : ℂ) (h : z ≠ p A.i) :
    localCoord (some A.i) A.high p z * localCoord none A.low p z =
      normalize p A.i A.j A.k := by
  change (z - p A.i) / (p A.k - p A.i) * ((p A.j - p A.i) / (z - p A.i)) = _
  rw [mul_comm,div_mul_div_cancel₀ (sub_ne_zero.mpr h)]
  rfl

theorem section_zero (e : project x = C.coord) : A.parameter x = 0 := by
  apply (A.vanishes (vicinity_self e)).mpr
  rw [same_vertices ((reconstruct_coord x).trans e)]
  exact V.val.property

end Tree.Axis

end LeanK6.Divisibility.Moduli
end
