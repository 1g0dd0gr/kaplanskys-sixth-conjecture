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

public import LeanK6.TensorNorms.CompatibleBases.AtStage

/-! # Uniform bounds along a fixed finite tree -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open LeanK6.Tree LeanK6.Structure LeanK6.Rigidity
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

attribute [local implicit_reducible] LeanK6.Tree.copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together State.sumWord

variable {T G z}
namespace Controlled

variable (D : T.Good N G)
include D

theorem atom (a : S) : T.Controlled G z (.atom a) := by
  rintro c ⟨he⟩
  change c = a at he
  subst a
  constructor
  · apply (D.ident (.atom c)).bound.congr
    intro n
    rw [tree,Setup.atom_u]
    change _ = (z c n : k) • (↑((z c n)⁻¹) : k) • (1 : Matrix (T.L c).V (T.L c).V k)
    rw [smul_smul,Units.mul_inv,one_smul]
  · apply (D.ident (.atom c)).bound.congr
    intro n
    rw [tree,Setup.atom_p]
    change _ = (↑((z c n)⁻¹) : k) • (z c n : k) • (1 : Matrix (T.L c).V (T.L c).V k)
    rw [smul_smul,Units.inv_mul,one_smul]

theorem sum {m : ℕ} {u : Fin m → W S} (h : ∀ i, T.Controlled G z (u i)) :
    T.Controlled G z (.sum u) := by
  rintro a ⟨i,j⟩
  obtain ⟨hu,hp⟩ := h i a j
  constructor
  · apply (Bound.comp D (D.inc m u i).bound hu).congr
    intro n
    rw [Matrix.mul_smul]
    rfl
  · apply (Bound.comp D hp (D.proj m u i).bound).congr
    intro n
    rw [Matrix.smul_mul]
    rfl

theorem tensor (hN : N ≠ 0) {u v : W S} (h : T.Controlled G z u) (h' : T.Controlled G z v) :
    T.Controlled G z (u.tensor v) := by
  rintro d ⟨a,c,i,j,l⟩
  obtain ⟨hu,hp⟩ := h a i
  obtain ⟨hu',hp'⟩ := h' c j
  constructor
  · apply (Bound.comp D (Bound.tensor D hu hu') (T.bounded_u G z a c d l)).congr
    intro n
    have e : (z a n * z c n) * (weight z a c d n)⁻¹ = z d n := by
      rw [weight,inv_div,mul_comm,div_mul_cancel]
    rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Units.val_mul,← Units.val_mul,e]
    rfl
  · apply (Bound.comp D (bounded_p z D hN a c d l) (Bound.tensor D hp hp')).congr
    intro n
    have e : weight z a c d n * ((z a n)⁻¹ * (z c n)⁻¹) = (z d n)⁻¹ := by
      rw [weight,← mul_inv,← div_eq_mul_inv,div_right_comm,div_self',one_div]
    rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Units.val_mul ((z a n)⁻¹),
      ← Units.val_mul,e]
    rfl

end Controlled
 
end LeanK6.Simple.Data
