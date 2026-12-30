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

public import LeanK6.Algebra.Splittings.TracePerfect
public import LeanK6.Algebra.Double.LiftBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Transport of the perfect trace pairing along changes of Hopf table. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module

variable {K H ι κ V W : Type} [Field K] [Ring H] [Algebra K H]
  [Fintype ι] [Fintype κ] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {t : Table ι} {t' : Table κ}
  (b : Basis ι K H) (hb : Fits b t)

theorem arrows_rep (φ : H →ₐ[K] Matrix V V K) (ψ : H →ₐ[K] Matrix W W K)
    (f : Matrix W V K) :
    f ∈ arrows (Block.rep b hb φ) (Block.rep b hb ψ) ↔
      ∀ h : H, f * φ h = ψ h * f := by
  constructor
  · intro he h
    have he' : ∀ i, f * φ (b i) = ψ (b i) * f := he
    have h' : h = ∑ i, b.coord i h • b i := (b.sum_repr h).symm
    conv_lhs => rw [h']
    simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.mul_smul,he',← Matrix.smul_mul,
      ← Matrix.sum_mul]
    simpa only [map_sum,map_smul] using congrArg (fun z => ψ z * f) h'.symm
  · exact fun he i => he (b i)

theorem arrows_change (b' : Basis κ K H) (hb' : Fits b' t')
    (A : Action t K V) (B : Action t K W) :
    arrows A B =
    arrows (Block.rep b' hb' (Block.actionHom b hb A))
      (Block.rep b' hb' (Block.actionHom b hb B)) := by
  ext f
  rw [arrows_rep]
  have hh := arrows_rep b hb (Block.actionHom b hb A) (Block.actionHom b hb B) f
  simpa only [arrows,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq,Block.rep,Block.basis_entry] using hh

include b hb in
theorem tracePerfect [CharZero K] {n : ℕ} {d : Fin n → ℕ} (e : H ≃ₐ[K] SplitAlg K d)
    (A : Action t K V) (B : Action t K W) :
    ∃ z : arrows B A ≃ₗ[K] Dual K (arrows A B),
      ∀ f g, z f g = Matrix.trace (f.val * g.val) := by
  rw [arrows_change b hb (splitBasis e) (split_fits e) B A,
    arrows_change b hb (splitBasis e) (split_fits e) A B]
  exact ⟨arrows.tracePerfect _ _,fun _ _ => rfl⟩

end LeanK6.TraceBounds.External
