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
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import LeanK6.Algebra.ScalarExtension.Regular
public import LeanK6.Divisibility.TensorProducts.PBW
public import LeanK6.Divisibility.ProductActions.CurtainSection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 195000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.General.RegularDouble
open Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.Ultra LeanK6.TraceBounds.Stage
open scoped Kronecker

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)

local notation "U" => universal t (read b)
local notation "D" => Presented t (read b)
local notation "R" => Faithful.L b hb

def basis : Basis (ι × ι) K D := by
  have sp : ⊤ ≤ Submodule.span K (Set.range (U).mon) := (span_top hb).ge
  have hd : Fintype.card (ι × ι) ≤ finrank K D := by
    simpa only [Fintype.card_prod,pow_two] using pbw_core b hb
  exact Basis.mk (linearIndependent_of_top_le_span_of_card_le_finrank sp hd) sp

theorem basis_apply (i j : ι) : basis b hb (i,j) = (U).R i * (U).A j := by
  rw [basis,Basis.mk_apply]
  rfl

abbrev regular : Letter.{0} t (read b) := ChangeField.regular (basis b hb)

local notation "R₀" => regular b hb

theorem restriction (x : ι) :
    (R₀).R.mat x = (R).mat x ⊗ₖ (1 : Matrix ι ι K) := by
  ext ⟨i,a⟩ ⟨j,c⟩
  change Algebra.leftMulMatrix (basis b hb) ((U).R x) (i,a) (j,c) = _
  rw [Algebra.leftMulMatrix_eq_repr_mul,basis_apply,← mul_assoc,(U).mul,Finset.sum_mul]
  simp_rw [smul_mul_assoc,← basis_apply b hb,map_sum,map_smul]
  simp only [Matrix.kronecker_apply,Faithful.L,Faithful.action,LinearMap.toMatrix_apply]
  change _ = b.coord i (b x * b j) * (1 : Matrix ι ι K) a c
  rw [hb.2]
  simp [Finsupp.single_apply,Matrix.one_apply,ite_and]

def includeCopy (K : Type) [Field K] (a : ι) : Matrix (ι × ι) ι K :=
  Matrix.of fun i j => if i.2 = a then (1 : Matrix ι ι K) i.1 j else 0

def projectCopy (K : Type) [Field K] (a : ι) : Matrix ι (ι × ι) K :=
  Matrix.of fun i j => if j.2 = a then (1 : Matrix ι ι K) i j.1 else 0

theorem inclusion (a : ι) : includeCopy K a ∈ arrows R (R₀).R := by
  intro x
  rw [restriction]
  ext ⟨i,j⟩ k
  simp [includeCopy,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem projection (a : ι) : projectCopy K a ∈ arrows (R₀).R R := by
  intro x
  rw [restriction]
  ext i ⟨j,k⟩
  simp [projectCopy,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem summand (a : ι) :
    ∃ (i : arrows R (R₀).R) (q : arrows (R₀).R R), q.val * i.val = 1 := by
  refine ⟨⟨_,inclusion b hb a⟩,⟨_,projection b hb a⟩,?_⟩
  change projectCopy K a * includeCopy K a = 1
  ext i j
  simp [includeCopy,projectCopy,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    mul_ite]

variable {V : Type} [Fintype V] [DecidableEq V] (C : Action t K V)

omit [DecidableEq ι] in
theorem orbit_unit (v : V → K) :
    Curtain.orbitRaw C v *ᵥ (fun i => (t.unitCoeff i : K)) = v := by
  have h := congrArg (fun M => M *ᵥ v) C.unit
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  refine Eq.trans ?_ h
  ext i
  simp only [Matrix.mulVec,dotProduct,Curtain.orbitRaw,Matrix.of_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

def copies (Z : Letter.{0} t (read b)) (n : ℕ) : Letter.{0} t (read b) :=
  Flag.TensorSlots.State.sumWord (fun _ : Fin n => Z)

theorem from_copies {Z : Letter.{0} t (read b)} {n : ℕ} (e : Fin n ≃ V)
    (i : arrows R Z.R) (q : arrows Z.R R) (h : q.val * i.val = 1) :
    ∃ (f : arrows (copies b Z n).R C) (s : Matrix (copies b Z n).V V K), f.val * s = 1 := by
  let a (l : Fin n) := Curtain.orbitRaw C (Pi.single (e l) 1) * q.val
  let z := i.val *ᵥ fun j => (t.unitCoeff j : K)
  have hz (l : Fin n) : a l *ᵥ z = Pi.single (e l) 1 := by
    dsimp only [a,z]
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,h,Matrix.mul_one,orbit_unit]
  let f : Matrix V (Σ _ : Fin n, Z.V) K := Matrix.of fun r w => a w.1 r w.2
  let s : Matrix (Σ _ : Fin n, Z.V) V K :=
    Matrix.of fun w c => if e w.1 = c then z w.2 else 0
  have hf : f ∈ arrows (copies b Z n).R C :=
    Flag.TensorSlots.State.good_sum (fun _ : Fin n => Z.R) C f
      (fun l => arrows.comp (Curtain.orbit_good b hb C (Pi.single (e l) 1)) q.property)
  refine ⟨⟨f,hf⟩,s,?_⟩
  change f * s = 1
  ext r c
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  change (∑ l, ∑ j, a l r j * (if e l = c then z j else 0)) = _
  simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero]
  change (∑ l, if e l = c then (a l *ᵥ z) r else 0) = _
  simp only [hz]
  rw [← Equiv.sum_comp e.symm]
  simp [Pi.single_apply,Matrix.one_apply]

section
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  (b : Basis ι (Local p) H) (hb : Fits b t) {n : ℕ} {d : Fin n → ℕ}
  (e : H ≃ₐ[Local p] SplitAlg (Local p) d)

include e in
theorem cover (C : Action t (Local p) V) :
    ∃ W : Tag b hb, ∃ (q : Matrix V W.V (Local p)) (i : Matrix W.V V (Local p)),
      Flag.TensorSlots.State.good W.act C q ∧ Flag.TensorSlots.State.good C W.act i ∧ q*i = 1 := by
  have : Nontrivial H := (Bialgebra.counitAlgHom (Local p) H).toRingHom.domain_nontrivial
  have : Nonempty ι := by
    let := Module.Finite.of_basis b
    apply Fintype.card_pos_iff.mp
    rw [← finrank_eq_card_basis b]
    exact Module.finrank_pos
  obtain ⟨i,q,h⟩ := summand b hb (Classical.arbitrary ι)
  obtain ⟨f,s,u⟩ := from_copies b hb C (Fintype.equivFin V).symm i q h
  let W : Tag b hb := ⟨copies b (regular b hb) (Fintype.card V),Form.sum (fun _ => .atom _)⟩
  obtain ⟨j,hj,hfj⟩ := Curtain.section_good b hb e W.act C f.val s f.property u
  exact ⟨W,f.val,j,f.property,hj,hfj⟩

end

end LeanK6.Divisibility.General.RegularDouble
end
