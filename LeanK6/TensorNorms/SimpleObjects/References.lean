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

public import LeanK6.TensorNorms.SimpleObjects.Data
public import LeanK6.TensorNorms.SimpleObjects.Dual
public import LeanK6.InvariantTensors.StructureConstants.Symbol

/-! # Choice of dual representatives and the self-dual sign (§5.2) -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
open LeanK6.Flag.TensorSlots

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S]

namespace Family
variable {x : Slot ι → K} {L : S → Letter.{0} t x} (A : Family L)

include A in
theorem iso_ne (a : S) {X : Letter.{0} t x} (q : Iso (L a) X) : q.f ≠ 0 := by
  intro he
  obtain ⟨i⟩ := A.pos a
  have hi := q.gf
  rw [he,Matrix.mul_zero] at hi
  simpa using congrArg (fun M => M i i) hi

include A in
theorem iso_scalar (a : S) {X : Letter.{0} t x} (q : Iso (L a) X)
    (f : Matrix X.V (L a).V K) (hf : f ∈ Maps (L a) X) : ∃ z : K, f = z • q.f := by
  obtain ⟨z,hz⟩ := A.schur a _ (Maps.comp q.hg hf)
  refine ⟨z,?_⟩
  have he := congrArg (q.f * ·) hz
  rwa [← Matrix.mul_assoc,q.fg,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at he

include A in
theorem iso_units (a : S) {X : Letter.{0} t x} (q r : Iso (L a) X) :
    ∃ z : Kˣ, r.f = (z : K) • q.f ∧ r.g = (↑(z⁻¹) : K) • q.g := by
  obtain ⟨z,hz⟩ := A.iso_scalar a q _ r.hf
  have hn : z ≠ 0 := fun e => A.iso_ne a r (hz.trans (by rw [e,zero_smul]))
  refine ⟨Units.mk0 z hn,hz,?_⟩
  change _ = z⁻¹ • q.g
  have he : r.g * r.f * q.g = q.g := by rw [r.gf,Matrix.one_mul]
  rw [hz,Matrix.mul_assoc,Matrix.smul_mul,q.fg,Matrix.mul_smul,Matrix.mul_one] at he
  rw [← he,inv_smul_smul₀ hn]

end Family

namespace Data
variable (T : Data b hb hs S)

def star (a : S) := Classical.choose (T.family.dual_label T.legal a)

def q (a : S) : Iso (T.L (T.star a)) (dual b hb hs (T.L a)) :=
  Classical.choice (Classical.choose_spec (T.family.dual_label T.legal a))

def shape : Structure.Shape S := ⟨T.e,T.star⟩

theorem star_star (a : S) : T.star (T.star a) = a :=
  T.family.determine _ _ ((T.q (T.star a)).trans (Legal.transpose_iso T.legal (T.q a)).symm)

theorem star_unit : T.star T.e = T.e := by
  have hu : Nonempty (Iso (dual b hb hs (T.L T.e)) (T.L T.e)) := by
    rw [T.unit_eq]
    exact ⟨⟨(1 : Matrix Unit Unit K),(1 : Matrix Unit Unit K),T.legal .dunit,T.legal .dunitInv,Matrix.one_mul _,Matrix.one_mul _⟩⟩
  obtain ⟨u⟩ := hu
  exact T.family.determine _ _ ((T.q T.e).trans u)

/-- The transpose of a self-dual identification is a scalar multiple of
it. Transposing twice forces this scalar to have square one. -/
theorem self_dual_sign (a : S) (q' : Iso (T.L a) (dual b hb hs (T.L a))) :
    q'.fᵀ = q'.f ∨ q'.fᵀ = -q'.f := by
  obtain ⟨z,hz⟩ := T.family.iso_scalar a q' _ (Legal.transpose_pair T.legal q'.hf)
  change q'.fᵀ = z • q'.f at hz
  have he := congrArg Matrix.transpose hz
  rw [Matrix.transpose_transpose,Matrix.transpose_smul,hz,smul_smul] at he
  have hsqu : z ^ 2 = 1 := by
    rw [pow_two]
    exact smul_left_injective K (T.family.iso_ne a q') (he.symm.trans (one_smul _ _).symm)
  rcases sq_eq_one_iff.mp hsqu with e|e
  · exact Or.inl (hz.trans (by rw [e,one_smul]))
  · exact Or.inr (hz.trans (by rw [e,neg_one_smul]))

end Data
end LeanK6.Simple
