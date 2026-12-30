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

public import LeanK6.ColoredSpheres.RibbonOperators.Contains

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The positive invariant ideal in each total degree -/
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

variable (ρ : J →ₐ[k] Module.End k A) (δ : A →ₐ[k] A) (W : Submodule k A)

def piece (i : ℕ) : Submodule k A := W ^ i ⊓ RibbonOperators.invSpace ρ

def pos : Submodule k A := ⨆ i : ℕ, piece ρ W (i+1) * ⊤

def slice (n : ℕ) : Submodule k A :=
  ⨆ (j : ℕ) (_ : j < n), piece ρ W (n-j) * W ^ j

variable {ρ W δ}

theorem good_piece (G : Generated ρ δ W) (i : ℕ) : Good ρ δ (piece ρ W i * ⊤) := by
  have hs : Stable ρ (piece ρ W i) := by
    intro g x hx
    rw [show ρ g x = counit (R:=k) g • x from hx.2 g]
    exact Submodule.smul_mem _ _ hx
  constructor
  · exact hs.mul (fun _ _ _ => Submodule.mem_top) G.compat
  · intro z hz
    suffices h : piece ρ W i * ⊤ ≤ (piece ρ W i * ⊤).comap δ.toLinearMap from h hz
    rw [Submodule.mul_le]
    intro x hx y _
    rw [Submodule.mem_comap,AlgHom.toLinearMap_apply,map_mul,G.power i x hx.1]
    exact Submodule.mul_mem_mul (Submodule.smul_mem _ _ hx) Submodule.mem_top
  · intro y hy z
    have h := Submodule.mul_mem_mul hy (show z ∈ (⊤ : Submodule k A) from Submodule.mem_top)
    rw [mul_assoc] at h
    exact mul_right_mono (a := piece ρ W i) le_top h

theorem good_pos (G : Generated ρ δ W) : Good ρ δ (pos ρ W) := by
  have hc (i : ℕ) : piece ρ W (i+1) * ⊤ ≤ pos ρ W :=
    le_iSup (fun i => piece ρ W (i+1) * ⊤) i
  constructor
  · intro g z hz
    suffices H : pos ρ W ≤ (pos ρ W).comap (ρ g) from H hz
    exact iSup_le fun i x hx => hc i ((good_piece G (i+1)).stable g x hx)
  · intro z hz
    suffices H : pos ρ W ≤ (pos ρ W).comap δ.toLinearMap from H hz
    exact iSup_le fun i x hx => hc i ((good_piece G (i+1)).scale x hx)
  · intro z hz y
    suffices H : pos ρ W ≤ (pos ρ W).comap (LinearMap.mulRight k y) from H hz
    exact iSup_le fun i x hx => hc i ((good_piece G (i+1)).right x hx y)

theorem piece_pos (i : ℕ) (hi : 0 < i) : piece ρ W i ≤ pos ρ W := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  intro x hx
  have H : piece ρ W (i+1) * ⊤ ≤ pos ρ W := le_iSup (fun i => piece ρ W (i+1) * ⊤) i
  simpa only [mul_one] using H (Submodule.mul_mem_mul hx
    (show (1:A) ∈ (⊤ : Submodule k A) from Submodule.mem_top))

theorem slice_le (n : ℕ) : slice ρ W n ≤ W ^ n := by
  refine iSup_le fun j => iSup_le fun hj => ?_
  have h : W ^ (n-j) * W ^ j = W ^ n := by rw [← pow_add,Nat.sub_add_cancel hj.le]
  exact le_trans (Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx.1 hy) h.le

theorem pos_slice (G : Generated ρ δ W) : pos ρ W ≤ ⨆ n : ℕ, slice ρ W n := by
  refine iSup_le fun i => ?_
  rw [← G.total,Submodule.mul_iSup]
  refine iSup_le fun j => le_iSup_of_le (i+1+j) ?_
  unfold slice
  refine le_iSup_of_le j ?_
  have h : j < i+1+j := by omega
  exact le_iSup_of_le h (by rw [Nat.add_sub_cancel])

theorem generated_slice [IsSemisimpleRing J] [Module.Finite k J] [CharZero k] [IsAlgClosed k]
    {T : Crossing k J} (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (hs : Function.Involutive (antipode k (A:=J))) : ∃ n : ℕ, W ^ n ≤ slice ρ W n := by
  obtain ⟨n,h⟩ := contains_tail G hb hs (good_pos G) piece_pos
  refine ⟨n,fun x hx => ?_⟩
  exact recover (slice ρ W) (fun i y hy => G.power i y (slice_le _ hy))
    (pos_slice G (h hx)) (G.power n x hx)

end Tails
end LeanK6.ColoredSpheres.Braid


