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

public import LeanK6.LinkInvariants.RibbonTangles.Wire
public import LeanK6.LinkInvariants.RibbonTangles.Meridian
public import LeanK6.ColoredSpheres.RibbonOperators.Dual

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility.TensorContractions
open LeanK6.IntegralTensors LeanK6.Ribbon LeanK6.GroundField LeanK6.RegularTrace
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix LinkedPair
open scoped Kronecker TensorProduct

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[K] SplitAlg K d)

local notation "S" => HopfAlgebra.antipode K (A := J)
local notation "ε" => Coalgebra.counit (R := K) (A := J)

/-- Coordinates of an isomorphism from the representative j to the dual of i. In the
self-dual case B represents an invariant nondegenerate form. -/
structure DualWitness (i j : Fin n) where
  B : Matrix (Fin (d i)) (Fin (d j)) K
  C : Matrix (Fin (d j)) (Fin (d i)) K
  BC : B * C = 1
  CB : C * B = 1
  invariant : Rep.Hom (component e j) (Rep.dual (component e i)) B

theorem dual_representative [∀ i, NeZero (d i)] (hs : Function.Involutive S)
    (i j : Fin n) (hij : component e i (S (LinkedPair.central e j)) ≠ 0) :
    Nonempty (DualWitness e i j) := by
  obtain ⟨k,f,hf⟩ := RibbonOperators.classify e hs i
  let B := LinearMap.toMatrix' f.toLinearMap
  let C := LinearMap.toMatrix' f.symm.toLinearMap
  have hBC : B * C = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one,LinearMap.mulVecLin_toMatrix',LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext
    intro x
    exact f.apply_symm_apply _
  have hCB : C * B = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one,LinearMap.mulVecLin_toMatrix',LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext
    intro x
    exact f.symm_apply_apply _
  have hB : Rep.Hom (component e k) (Rep.dual (component e i)) B := by
    intro x
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext
    intro y
    exact (hf x _).symm
  have hjk : j = k := by
    by_contra h
    apply hij
    have he := congrArg (· * C) (hB (LinkedPair.central e j))
    rw [Matrix.mul_assoc,hBC,Matrix.mul_one,central_at,ite_eq_right h,
      Matrix.mul_zero,Matrix.zero_mul,Rep.dual_apply] at he
    exact Matrix.transpose_injective (he.trans Matrix.transpose_zero.symm)
  subst k
  exact ⟨B,C,hBC,hCB,hB⟩

/-- Schur's lemma in the chosen splitting. -/
theorem scalar_end (i : Fin n) (F : Matrix (Fin (d i)) (Fin (d i)) K)
    (hf : Rep.Hom (component e i) (component e i) F) : ∃ c : K, F = c • 1 := by
  have h : F ∈ Set.range (Matrix.scalar (Fin (d i))) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro r s _
    obtain ⟨x,hx⟩ := component_surj e i (Matrix.single r s 1)
    rw [← hx]
    exact hf x
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

namespace DualWitness
variable {e} {i j : Fin n} (w : DualWitness e i j)

theorem inverse_invariant : Rep.Hom (Rep.dual (component e i)) (component e j) w.C := by
  intro x
  calc
    _ = w.C * (w.B * component e j x) * w.C := by rw [← Matrix.mul_assoc,w.CB,Matrix.one_mul]
    _ = _ := by rw [← w.invariant x,Matrix.mul_assoc,Matrix.mul_assoc _ w.B,w.BC,Matrix.mul_one]

include w in
/-- Orientation reversal on an ordinary label is the contragredient trace. -/
theorem dual_character (x : J) : character e j x = character e i (S x) := by
  change Matrix.trace (component e j x) = Matrix.trace (component e i (S x))
  rw [← Matrix.trace_transpose (component e i (S x)), ← Rep.dual_apply]
  calc
    _ = Matrix.trace (w.C * (w.B * component e j x)) := by
      rw [← Matrix.mul_assoc,w.CB,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.trace_mul_comm,← w.invariant x,Matrix.mul_assoc,w.BC,Matrix.mul_one]

include w in
theorem dimension [CharZero K] : d j = d i := by
  have h := w.dual_character 1
  simp only [HopfAlgebra.antipode_one,character_apply,map_one,Pi.one_apply,
    Matrix.trace_one,Fintype.card_fin] at h
  exact_mod_cast h


variable [∀ i, NeZero (d i)]

/-- Involutivity sends an invariant B to another such transpose.
Schur forces a scalar and transposing twice forces its square to be 1.
The inverse form changes with the same sign. -/
theorem self_dual_sign (q : DualWitness e i i) (hs : Function.Involutive S) :
    ∃ c : K, (c = 1 ∨ c = -1) ∧ q.Bᵀ = c • q.B ∧ q.Cᵀ = c • q.C := by
  have ht : Rep.Hom (component e i) (Rep.dual (component e i)) q.Bᵀ := by
    simpa only [Rep.double _ hs] using Rep.transpose _ _ q.invariant
  obtain ⟨c,hc⟩ := scalar_end e i _ (Rep.comp _ _ _ ht q.inverse_invariant)
  have hb : q.Bᵀ = c • q.B := by
    calc
      _ = q.B * (q.C * q.Bᵀ) := by rw [← Matrix.mul_assoc,q.BC,Matrix.one_mul]
      _ = _ := by rw [hc,Matrix.mul_smul,Matrix.mul_one]
  have hn : q.B ≠ 0 := by
    intro h
    exact zero_ne_one ((Matrix.zero_mul _).symm.trans ((congrArg (· * q.C) h.symm).trans q.BC))
  have he := congrArg Matrix.transpose hb
  rw [Matrix.transpose_transpose, Matrix.transpose_smul, hb, smul_smul] at he
  have hsq : c ^ 2 = 1 := by
    rw [pow_two]
    exact smul_left_injective K hn (he.symm.trans (one_smul _ _).symm)
  refine ⟨c,sq_eq_one_iff.mp hsq,hb,?_⟩
  have hcb : q.Cᵀ * q.Bᵀ = 1 := by rw [← Matrix.transpose_mul,q.BC,Matrix.transpose_one]
  calc
    _ = q.Cᵀ * (q.Bᵀ * (c • q.C)) := by
      have hBC : q.Bᵀ * (c • q.C) = 1 := by
        rw [hb,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,hsq,one_smul,q.BC]
      rw [hBC,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hcb,Matrix.one_mul]

/-- Exchanging the sides of a ribbon cap or cup at a self-dual letter multiplies each by
the same sign. -/
theorem side_exchange (q : DualWitness e i i) (hs : Function.Involutive S) :
    let I := (1 : Matrix (Fin (d i)) (Fin (d i)) K)
    ∃ c : K, (c = 1 ∨ c = -1) ∧
      Rep.down K (Fin (d i)) * (q.B ⊗ₖ I) = c • (Rep.down K (Fin (d i)) * (I ⊗ₖ q.B)) ∧
      (q.C ⊗ₖ I) * Rep.up K (Fin (d i)) = c • ((I ⊗ₖ q.C) * Rep.up K (Fin (d i))) := by
  obtain ⟨c,hc,hb,hi⟩ := q.self_dual_sign hs
  refine ⟨c,hc,?_,?_⟩
  · ext u ⟨x,y⟩
    simpa [Rep.down,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
      using congrArg (fun M => M x y) hb
  · ext ⟨x,y⟩ u
    simpa [Rep.up,Rep.down,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
      using congrArg (fun M => M y x) hi

end DualWitness

end LeanK6.Divisibility.TensorContractions
