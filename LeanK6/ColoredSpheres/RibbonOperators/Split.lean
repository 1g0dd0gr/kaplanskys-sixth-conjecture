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

public import LeanK6.ColoredSpheres.RibbonOperators.Balance
public import LeanK6.Algebra.GroundField
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Split simple modules and antipode invariance of the ribbon element -/
noncomputable section
open LeanK6.RegularTrace
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

open LeanK6.GroundField
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

def slot (i : Fin n) : J →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k :=
  (Pi.evalAlgHom k _ i).comp e.toAlgHom

def simple (i : Fin n) : J →ₐ[k] Module.End k (Fin (d i) → k) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp (slot e i)

theorem slot_surj (i : Fin n) : Function.Surjective (slot e i) := by
  intro A
  obtain ⟨u,hu⟩ := e.surjective (Pi.single i A)
  exact ⟨u,by change e u i = A; simp [hu]⟩

theorem central_scalar (i : Fin n) (z : J) (hz : ∀ x, Commute z x) :
    ∃ t : k, slot e i z = t • 1 := by
  have h : slot e i z ∈ Set.range (Matrix.scalar (Fin (d i))) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro r s _
    obtain ⟨x,hx⟩ := slot_surj e i (Matrix.single r s 1)
    rw [← hx]
    exact (hz x).symm.map (slot e i)
  obtain ⟨t,ht⟩ := h
  refine ⟨t,ht.symm.trans ?_⟩
  exact Algebra.algebraMap_eq_smul_one t

theorem eq_of_slots {x y : J} (h : ∀ i, slot e i x = slot e i y) : x = y :=
  e.injective (funext h)

theorem central_eq [CharZero k] [∀ i, NeZero (d i)] {x y : J}
    (hx : ∀ g, Commute x g) (hy : ∀ g, Commute y g)
    (h : ∀ i, Matrix.trace (slot e i x) = Matrix.trace (slot e i y)) : x = y := by
  apply eq_of_slots e
  intro i
  obtain ⟨a,ha⟩ := central_scalar e i x hx
  obtain ⟨b,hb⟩ := central_scalar e i y hy
  have t := h i
  rw [ha,hb,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul] at t
  rw [ha,hb,mul_right_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (d i))) t]

namespace Crossing
variable (T : Crossing k J)
local notation "S" => antipode k (A:=J)

theorem curl_alt (hs : Function.Involutive S) :
    T.curl = ∑ i, S (T.r i) * T.l i := by
  have h := congrArg (fun z => LinearMap.mul' k J ((S).lTensor J (TensorProduct.comm k J J z)))
    T.simultaneous
  simpa only [raw,curl,map_sum,TensorProduct.comm_tmul,LinearMap.lTensor_tmul,hs _,
    LinearMap.mul'_apply] using h.symm

theorem S_curl_reverse (hs : Function.Involutive S) : S T.curl = (T.reverse hs).twist := by
  simp only [curl,map_sum,antipode_product k,hs _,twist,reverse]

include e in
theorem antipode_curl [CharZero k] [∀ i, NeZero (d i)] (hs : Function.Involutive S) :
    S T.curl = T.curl := by
  rw [T.S_curl_reverse hs]
  apply central_eq e ((T.reverse hs).twist_commute hs) (T.curl_commute hs)
  intro i
  rw [T.curl_alt hs]
  simp only [twist,reverse,map_sum,map_mul,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun _ _ => Matrix.trace_mul_comm _ _

theorem simple_scalar (i : Fin n) (hs : Function.Involutive S) :
    ∃ t : k, simple e i T.curl = t • 1 := by
  obtain ⟨t,h⟩ := central_scalar e i T.curl (T.curl_commute hs)
  refine ⟨t,?_⟩
  change Matrix.toLinAlgEquiv' (slot e i T.curl) = _
  rw [h,map_smul,map_one]

end Crossing

end LeanK6.ColoredSpheres.Braid

