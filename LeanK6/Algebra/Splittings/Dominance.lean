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

public import LeanK6.Algebra.Splittings.Family
public import LeanK6.Algebra.Double.Generators
public import LeanK6.TensorNorms.Filtrations.Natural

public section

/-! # Covering all simple blocks in a single restriction

Restrict the direct sum of one copy of each simple of the split
extension. A change of basis puts the restriction in the prescribed
matrix coordinates. Faithfulness forces each multiplicity to be
positive. No choice of splitting of tensor powers enters this result.
-/

noncomputable section
namespace LeanK6.TraceBounds.Center

open LeanK6.GroundField LeanK6.LocalBridge LeanK6.Power.Half Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ}
  {V : Type*} [Fintype V] [DecidableEq V]

theorem rho_entry (m : Fin n → ℕ) (a : BlockIx d) (x y : Coord d m) :
    rho K m a x y = if x.2.val = y.2.val then atomCoeff K a x.1 y.1 else 0 := by
  obtain ⟨j, r, s⟩ := a
  obtain ⟨⟨i, u⟩, b⟩ := x
  obtain ⟨⟨l, v⟩, c⟩ := y
  by_cases h : i = j
  · subst i
    by_cases k : l = j
    · subst l
      by_cases h₁ : u = r <;> by_cases h₂ : v = s <;>
        simp [rho, Matrix.mul_apply, injCol_apply, atomCoeff, h₁, h₂, Fin.val_inj]
    · simp [rho, Matrix.mul_apply, injCol_apply, atomCoeff, k]
  · simp [rho, Matrix.mul_apply, injCol_apply, atomCoeff, h]

/-- One copy of each simple detects each coefficient of every element. -/
theorem faithful (u : BlockIx d → K) (a : BlockIx d) :
    (actionOnBlocks K d (fun _ => 1)).eval u
      ⟨⟨a.1,a.2.1⟩,0⟩ ⟨⟨a.1,a.2.2⟩,0⟩ = u a := by
  simp only [Action.eval, LinearMap.coe_mk, AddHom.coe_mk, actionOnBlocks,
    Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,rho_entry,ite_true]
  rw [Fintype.sum_eq_single a]
  · simp [atomCoeff]
  · rintro ⟨j,c,f⟩ h
    obtain ⟨i,r,s⟩ := a
    by_cases hi : i = j
    · subst j
      have hh : ¬ (r = c ∧ s = f) := by
        rintro ⟨rfl,rfl⟩
        exact h rfl
      simp [atomCoeff,hh]
    · simp [atomCoeff,hi]

variable [∀ j, NeZero (d j)] (R : Action (matrixTable d) K V)
  (D : ∀ a, Cut (R.pieces.E a))

@[expose, implicit_reducible] def mult (j : Fin n) : ℕ := (D j).rank

@[expose] def enter : Matrix V (Coord d (mult R D)) K :=
  Matrix.of fun v z => (R.pieces.packetFor D).inc z.1 v z.2

@[expose] def leave : Matrix (Coord d (mult R D)) V K :=
  Matrix.of fun z v => (R.pieces.packetFor D).proj z.1 z.2 v

theorem enter_leave : enter R D * leave R D = 1 := by
  rw [← (R.pieces.packetFor D).total]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sigma, Matrix.sum_apply]
  rfl

theorem leave_enter : leave R D * enter R D = 1 := by
  let P := R.pieces.packetFor D
  ext ⟨i,a⟩ ⟨j,b⟩
  change (P.proj i * P.inc j) a b = _
  by_cases h : i = j
  · subst j
    rw [P.split]
    simp [Matrix.one_apply]
  · rw [P.disjoint _ _ h]
    simp [h]

theorem sandwich (h : BlockIx d) :
    leave R D * R.mat h * enter R D = rho K (mult R D) h := by
  ext i j
  change ((R.pieces.packetFor D).proj i.1 * R.mat h *
    (R.pieces.packetFor D).inc j.1) i.2 j.2 = _
  rw [(R.pieces.packetFor D).entries,rho_entry]

theorem pos (j : Fin n) (h : R.mat ⟨j,0,0⟩ ≠ 0) : 0 < mult R D j := by
  by_contra! hn
  have hz : (D j).rank = 0 := Nat.eq_zero_of_le_zero hn
  have : IsEmpty (Fin (D j).rank) := by rw [hz]; infer_instance
  apply h
  change R.pieces.E j = _
  rw [← (D j).ip]
  ext a b
  simp [Matrix.mul_apply]

variable {l : ℕ} {e : Fin l → ℕ} {y : Slot (BlockIx d) → K}
  (G : Generators (matrixTable d) y (matrixTable e))

@[expose] def conjugate (A : Action (matrixTable e) K V) :
    Action (matrixTable e) K (Coord d (mult R D)) where
  mat a := leave R D * A.mat a * enter R D
  unit := by
    simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,leave_enter] using congrArg (fun M => leave R D * M * enter R D) A.unit
  mul a b := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (enter R D),
      enter_leave,Matrix.mul_one,Matrix.mul_assoc (leave R D),A.mul]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem restriction (A : Action (matrixTable e) K V) :
    (G.action (conjugate R D A)).mat = fun h => leave R D * (G.action A).mat h * enter R D := by
  funext h
  simp only [Generators.action,Action.eval,LinearMap.coe_mk,AddHom.coe_mk,conjugate,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- For a faithful inclusion of algebras it suffices to detect each
first diagonal idempotent. Only these finite tests are assumed here. -/
theorem cover (detect : ∀ j, G.act ⟨j,0,0⟩ ≠ 0) :
    ∃ m : Fin n → ℕ, (∀ j, 0 < m j) ∧
      ∃ A : Action (matrixTable e) K (Coord d m), (G.action A).mat = rho K m := by
  let A := actionOnBlocks K e (fun _ => 1)
  let R := G.action A
  let D := fun j => cut _ (R.pieces.idem j)
  refine ⟨mult R D,fun j => pos R D j ?_,conjugate R D A,?_⟩
  · intro h
    apply detect j
    funext a
    have he := faithful (G.act ⟨j,0,0⟩) a
    rw [← he]
    change R.mat ⟨j,0,0⟩ _ _ = _
    rw [h]
    rfl
  · rw [restriction]
    exact funext (sandwich R D)

end LeanK6.TraceBounds.Center

namespace LeanK6.Power.Half.arrows
open LeanK6.GroundField Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {t : Table ι}
    {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {A : Action t K U} {B : Action t K V}
variable {κ : Type*} [Fintype κ] {T : Table κ} {y : Slot κ → K}
  (G : Generators T y t)

theorem restrict {f : Matrix V U K} (hf : f ∈ arrows A B) :
    f ∈ arrows (G.action A) (G.action B) := by
  intro j
  simp only [Generators.action,Action.eval,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,hf _]

end LeanK6.Power.Half.arrows
