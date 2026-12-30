/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The finite-dimensional criterion and lifting of invariant homogeneous vectors in Proposition 3.3.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Degrees

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

variable {A : Type*} [Ring A] [Algebra k A] {ρ : J →ₐ[k] Module.End k A}
  {δ : A →ₐ[k] A} {W : Submodule k A}

theorem degree_end [CharZero k] (G : Generated ρ δ W) (fin : Module.Finite k A) :
    ∃ d : ℕ, 0 < d ∧ W ^ d ≤ ⊥ := by
  obtain ⟨c,_,hc,_,hs,_⟩ := components G
  choose m hm using hs
  obtain ⟨s,h⟩ := Module.finite_def.mp fin
  let d := s.sup m + 1
  have hd : (⊤ : Submodule k A) ≤ LinearMap.ker (c d) := by
    rw [← h]
    exact Submodule.span_le.mpr fun x hx => hm x d
      (Nat.le_succ_of_le (Finset.le_sup (f:=m) hx))
  refine ⟨d,Nat.succ_pos _,fun x hx => ?_⟩
  exact (hc d x hx).symm.trans (LinearMap.mem_ker.mp (hd Submodule.mem_top))

theorem finite_of_end (G : Generated ρ δ W) {d : ℕ} (h : W ^ d ≤ ⊥) :
    Module.Finite k A := by
  have he : (⊤ : Submodule k A) ≤ below W d := by
    rw [← G.total]
    apply iSup_le
    intro n
    rcases le_total n d with hn | hn
    · exact below_le hn
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add,eq_bot_iff.mpr h,Submodule.bot_mul]
      exact bot_le
  rw [Module.finite_def,← eq_top_iff.mpr he]
  exact below_fg G.fg d

theorem lift_invariant [IsSemisimpleRing J] (G : Generated ρ δ W)
    {F : Type*} [Ring F] [Algebra k F] {σ : J →ₐ[k] Module.End k F}
    (q : A →ₐ[k] F) (he : Equivariant ρ σ q.toLinearMap)
    (n : ℕ) (y : F) (hy : y ∈ piece σ (W.map q.toLinearMap) n) :
    ∃ x ∈ piece ρ W n, q x = y := by
  have hx : y ∈ (W.map q.toLinearMap) ^ n := hy.1
  rw [← Submodule.map_pow] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨u,hu,hui⟩ := normalized_integral k J
  refine ⟨ρ u x,⟨G.pow n u x hx,?_⟩,?_⟩
  · intro g
    rw [← mul_apply_eq_comp,← map_mul,hui,map_smul]
    rfl
  · change q.toLinearMap (ρ u x) = _
    rw [he,hy.2 u,hu,one_smul]

end Divisibility.InvariantHomology
