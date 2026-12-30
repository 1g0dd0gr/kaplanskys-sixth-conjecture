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

public import LeanK6.Rigidity.PeriodMaps.RawIncidence
public import LeanK6.Rigidity.PeriodMaps.Marking
public import LeanK6.Rigidity.PeriodMaps.Endpoint
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5700

/-!
§4.4. On a raw four-point block with invariant vectors in all four disks, both central
peripheral motions and all marking rotations are trivial. This gives a flat inclusion
of the tensor unit.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct Coalgebra
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Selection Unpack Atlas Pentagon InvariantIntegral FourFaces

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)
  {r : ℕ}

section Unit
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
  (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y)

theorem block_unit {x : X} (hx : x ∈ invSpace a) (y : Y) :
    T.block a b (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := by
  have e := congrArg (acts b y) T.counit_l
  simp only [map_sum, map_smul, acts_apply, map_one, one_apply_eq_self] at e
  rw [T.block_tmul]
  have hu (g : J) : a g x = counit (R:=k) g • x := hx g
  simp only [hu, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, e]

theorem turn_unit {x : X} {y : Y} (hx : x ∈ invSpace a) (hy : y ∈ invSpace b) :
    T.fullTurn a b (x ⊗ₜ[k] y) = x ⊗ₜ[k] y := by
  rw [T.fullTurn_apply, block_unit T a b hx, block_unit T b a hy]

end Unit

local notation "A₄" => multiAction C T 3
local notation "act₀" => fun p => Label.act (wordOf C p)
local notation "V" => fun p => Label.X (wordOf C p)
variable (a b c l : List ι)
local notation "W" => invSpace (Action.src A₄ (a,b,c,l))
variable (x : invSpace (Label.act (wordOf C a))) (y : invSpace (Label.act (wordOf C b)))
  (z : invSpace (Label.act (wordOf C c))) (w : invSpace (Label.act (wordOf C l)))
local notation "u" => units4 C T a b c l x y z w

theorem rotation_unit (j : Fin 4) :
    frameSlot C T 3 (a,b,c,l) j.val (u).val = (u).val := by
  have hx : (wordOf C a).act T.curl x.val = x.val := by
    rw [x.property, T.counit_curl, one_smul]
  have hy : (wordOf C b).act T.curl y.val = y.val := by
    rw [y.property, T.counit_curl, one_smul]
  have hz : (wordOf C c).act T.curl z.val = z.val := by
    rw [z.property, T.counit_curl, one_smul]
  have hw : (wordOf C l).act T.curl w.val = w.val := by
    rw [w.property, T.counit_curl, one_smul]
  fin_cases j
  · exact congrArg (· ⊗ₜ[k] (y.val ⊗ₜ[k] (z.val ⊗ₜ[k] w.val))) hx
  · exact congrArg (fun v => x.val ⊗ₜ[k] (v ⊗ₜ[k] (z.val ⊗ₜ[k] w.val))) hy
  · exact congrArg (fun v => x.val ⊗ₜ[k] (y.val ⊗ₜ[k] (v ⊗ₜ[k] w.val))) hz
  · exact congrArg (fun v => x.val ⊗ₜ[k] (y.val ⊗ₜ[k] (z.val ⊗ₜ[k] v))) hw

theorem peripheral_unit (i : Bool) :
    sourceTurn T (act₀ a) (act₀ b) (act₀ c) i (u).val = (u).val := by
  cases i with
  | false =>
    change (exchange T (act₀ b) (act₀ c) (V l)).lTensor (V a)
      (x.val ⊗ₜ[k] (y.val ⊗ₜ[k] (z.val ⊗ₜ[k] w.val))) = _
    rw [LinearMap.lTensor_tmul, exchange_apply, turn_unit T _ _ y.property z.property,
      TensorProduct.assoc_tmul]
    rfl
  | true =>
    change exchange T (act₀ a) (act₀ b) (V c ⊗[k] V l)
      (x.val ⊗ₜ[k] (y.val ⊗ₜ[k] (z.val ⊗ₜ[k] w.val))) = _
    rw [exchange_apply, turn_unit T _ _ x.property y.property, TensorProduct.assoc_tmul]
    rfl

structure MotionAt (r : ℕ) (p : Period k (Four.Framed r) (Dual k W)) where
  σ : Four.Framed r →* Module.End k W
  dual : p.T = Adjoint.dualAction σ
  twist : ∀ i v, (σ (Four.rotation r i) v).val = frameSlot C T 3 (a,b,c,l) i.val v.val
  turns : ∀ i v, (σ (Canonical.peripheral r (MonoidHom.id (Four.Framed r)) i) v).val = sourceTurn T (act₀ a) (act₀ b) (act₀ c) i v.val

theorem MotionAt.flat [NeZero r] {p : Period k (Four.Framed r) (Dual k W)}
    (m : MotionAt C T a b c l r p) (g : Four.Framed r) (v : Dual k W) :
    p.T g v u = v u := by
  let L : Subgroup (Four.Framed r) := {
    carrier := {g | m.σ g u = u}
    one_mem' := by change m.σ 1 u = u; rw [map_one, one_apply_eq_self]
    mul_mem' := by
      intro g h hg hh
      change m.σ g u = u at hg
      change m.σ h u = u at hh
      change m.σ (g*h) u = u
      rw [map_mul, mul_apply_eq_comp, hh, hg]
    inv_mem' := by
      intro g hg
      change m.σ g⁻¹ u = u
      change m.σ g u = u at hg
      have e := congrArg (m.σ g⁻¹) hg
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at e
      exact e.symm }
  have all : ⊤ ≤ L := by
    rw [← Four.generate r, Subgroup.closure_le]
    rintro g (rfl | rfl | ⟨i, rfl⟩)
    · exact Subtype.ext ((m.turns false u).trans (peripheral_unit C T a b c l x y z w false))
    · exact Subtype.ext ((m.turns true u).trans (peripheral_unit C T a b c l x y z w true))
    · exact Subtype.ext ((m.twist i u).trans (rotation_unit C T a b c l x y z w i))
  rw [m.dual]
  exact congrArg v (show m.σ g⁻¹ u = u from all (Subgroup.mem_top g⁻¹))

end LeanK6.PeriodMaps.Family
