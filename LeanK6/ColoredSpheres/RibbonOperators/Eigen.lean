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

public import LeanK6.ColoredSpheres.RibbonOperators.Tails
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Recovering a homogeneous component by a single dilation -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U V : Submodule k A}
variable [CharZero k]

theorem power_injective : Function.Injective (fun n : ℕ => (2:k)^n) := by
  intro i j h
  apply Nat.pow_right_injective (a:=2) le_rfl
  change (2:k)^i = 2^j at h
  change (2:ℕ)^i = 2^j
  exact_mod_cast h

theorem recover (U : ℕ → Submodule k A)
    (h : ∀ n : ℕ, ∀ x ∈ U n, δ x = (2:k)^n • x)
    {n : ℕ} {x : A} (hx : x ∈ ⨆ i, U i) (hw : δ x = (2:k)^n • x) : x ∈ U n := by
  let E (i : ℕ) := Module.End.eigenspace δ.toLinearMap ((2:k)^i)
  have hi : iSupIndep E := (Module.End.eigenspaces_iSupIndep δ.toLinearMap).comp power_injective
  have he (i) : U i ≤ E i := fun y hy => Module.End.mem_eigenspace_iff.mpr (h _ y hy)
  have hu : (⨆ i, U i) ≤ U n ⊔ (⨆ (i) (_ : i ≠ n), E i) := by
    refine iSup_le fun i => ?_
    by_cases hn : i = n
    · subst i; exact le_sup_left
    have hi' : E i ≤ (⨆ (j) (_ : j ≠ n), E j) :=
      (le_iSup (fun _ : i ≠ n => E i) hn).trans
        (le_iSup (fun j => ⨆ (_ : j ≠ n), E j) i)
    exact (he i).trans (hi'.trans le_sup_right)
  obtain ⟨y,hy,z,hz,hyz⟩ := Submodule.mem_sup.mp (hu hx)
  have hz' : z ∈ E n := by
    rw [eq_sub_of_add_eq' hyz]
    exact (E n).sub_mem (Module.End.mem_eigenspace_iff.mpr hw) (he _ hy)
  have h0 : z = 0 := (Submodule.disjoint_def.mp (hi n)) z hz' hz
  rwa [← hyz,h0,add_zero]

theorem Generated.recover (G : Generated ρ δ W) {n : ℕ} {x : A}
    (hw : δ x = (2:k)^n • x) : x ∈ W ^ n :=
  Tails.recover (fun i => W ^ i) G.power (by rw [G.total]; exact Submodule.mem_top) hw

end Tails
end LeanK6.ColoredSpheres.Braid


