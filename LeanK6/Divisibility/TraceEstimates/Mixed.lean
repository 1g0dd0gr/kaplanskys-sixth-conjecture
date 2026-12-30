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
§6.1, the bound on every summand in the multilinear expansion.
Track both sides with the cardinality of the chosen subset of positions,
including zero arrows and empty blocks.
-/
module
public import LeanK6.InvariantTensors.IntegralBases

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility

open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.Flag.TensorSlots hiding Letter Slot

open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

open LeanK6.Power Central

section Mixed
variable {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    {w : AddValuation F (WithTop ℝ)} {C D : ℝ} {P : Words F W}
    (H : Coarse P w C D)

omit [AddCommGroup W] in
/-- Explicitly group the letters according to their positions, keeping
their exact counts even if the two letters agree. -/
theorem sort_with_counts {l : ℕ} (S : Finset (Fin l)) (x y : W) :
    ∃ e : Fin (S.card + (l-S.card)) ≃ Fin l,
      (S.piecewise (fun _ => x) (fun _ => y)) ∘ e =
      Fin.append (fun _ : Fin S.card => x) (fun _ : Fin (l-S.card) => y) := by
  let I := {i : Fin l // i ∈ S}
  let J := {i : Fin l // i ∉ S}
  let a : Fin S.card ≃ I := (Fintype.equivFinOfCardEq (show Fintype.card I = S.card by
    simp [I])).symm
  let b : Fin (l-S.card) ≃ J := (Fintype.equivFinOfCardEq (show Fintype.card J = l-S.card by
    simp [J,Fintype.card_subtype_compl])).symm
  let e := finSumFinEquiv.symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨e,?_⟩
  funext i
  cases i using Fin.addCases with
  | left i =>
    have he : e (Fin.castAdd (l-S.card) i) = (a i).val := by
      unfold e
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
      rfl
    rw [Function.comp_apply,he,Fin.append_left]
    exact Finset.piecewise_eq_of_mem _ _ _ (a i).property
  | right i =>
    have he : e (Fin.natAdd S.card i) = (b i).val := by
      unfold e
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [Function.comp_apply,he,Fin.append_right]
    exact Finset.piecewise_eq_of_notMem _ _ _ (b i).property

variable (empty_error : Fee C 0 (P.pure 0 0) ∧ Fee C (P.pure 0 0) 0)
include H empty_error

/-- The uniform error bound in b(f^⊗j) = j s(f) + O(1). -/
theorem pure_error (x : W) (j : ℕ) :
    Fee C (j • P.stable C x) (P.pure x j) ∧
    Fee C (P.pure x j) (j • P.stable C x) := by
  by_cases hx : x = 0
  · subst x
    obtain _ | j := j
    · rw [zero_smul]
      exact empty_error
    rw [P.stable_zero,H.zero_power _ (Nat.succ_pos j),succ_nsmul,WithTop.add_top]
    simp [Fee]
  have h := abs_le.mp (H.tracks hx j)
  rw [P.stable_ne_zero hx,H.pure_eq hx,← WithTop.coe_nsmul,nsmul_eq_mul]
  simp only [Fee,← WithTop.coe_add,WithTop.coe_le_coe]
  constructor <;> linarith

/-- Each ordered mixed term has value j s(f) + (l − j) s(g)
up to one constant, independent of the term, j, l and the two maps. -/
theorem mixed_error (x y : W) {l : ℕ} (S : Finset (Fin l)) :
    let t := S.card • P.stable C x + (l-S.card) • P.stable C y
    let a := S.piecewise (fun _ => x) (fun _ => y)
    Fee (C+C+C+D) t (P.cost a) ∧ Fee (C+C+C+D) (P.cost a) t := by
  obtain ⟨e,he⟩ := sort_with_counts S x y
  let a := S.piecewise (fun _ => x) (fun _ => y)
  have hl : Fee D (P.cost (a ∘ e)) (P.cost a) := H.reindex a e
  have hu : Fee D (P.cost a) (P.cost (a ∘ e)) := by
    have h := H.reindex (a ∘ e) e.symm
    simpa only [Fee,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using h
  change a ∘ e = _ at he
  rw [he] at hl hu
  obtain ⟨lx,ux⟩ := pure_error H empty_error x S.card
  obtain ⟨ly,uy⟩ := pure_error H empty_error y (l-S.card)
  constructor
  · exact (((lx.add ly).trans (s:=C) (H.lower x y _ _)).trans hl)
  · exact ((hu.trans (s:=C) (H.upper x y _ _)).trans (ux.add uy)).widen
      (by linarith only)

/-- A lower bound for the expansion uniform in the number of terms. -/
theorem expansion_bound (x y : W) (l : ℕ) :
    Fee (C+C+C+D) (l • min (P.stable C x) (P.stable C y)) (P.pure (x+y) l) := by
  let f (S : Finset (Fin l)) := P.word l (S.piecewise (fun _ => x) (fun _ => y))
  have he := (P.word l).map_add_univ (fun _ => x) (fun _ => y)
  change P.word l (fun _ => x+y) = ∑ S, f S at he
  rw [Words.pure,Words.cost,he]
  apply (H.norm l).sum_shift
  intro S _
  have hl : S.card + (l-S.card) = l := Nat.add_sub_of_le (by
    simpa only [Fintype.card_fin] using S.card_le_univ)
  have h := (mixed_error H empty_error x y S).1
  refine le_trans ?_ h
  have e := add_le_add
    (nsmul_le_nsmul_right (min_le_left (P.stable C x) (P.stable C y)) S.card)
    (nsmul_le_nsmul_right (min_le_right (P.stable C x) (P.stable C y)) (l-S.card))
  rwa [← add_nsmul,hl] at e

/-- Pass to the limit after the two-sided estimate for all mixed terms. -/
theorem mixed_norm : IsNorm w (P.stable C) where
  top := P.stable_top C
  smul a x := by
    by_cases ha : a = 0
    · rw [ha,zero_smul,P.stable_zero,w.map_zero,WithTop.top_add]
    by_cases hx : x = 0
    · rw [hx,smul_zero,P.stable_zero,WithTop.add_top]
    obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr ha)
    rw [P.stable_ne_zero (smul_ne_zero ha hx),P.stable_ne_zero hx,
      H.rate_smul ha hx hd.symm,WithTop.coe_add,hd]
  add x y := H.incoming (D := C+C+C+D) _ _ (expansion_bound H empty_error x y)

end Mixed

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)} {N : ℕ}
  {Q : Central b hb N} {γ : Block.Realizes.{0} G z}
  {U V : Letter.{0} t (read b)}

open Central.Powering

/-- In degree zero the word is the identity of the tensor unit, even
when all morphisms U → V vanish. -/
theorem stable_mixed (L : Q.Ledger γ) (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V) :
    IsNorm (ν p) (L.cost u v) := by
  apply mixed_norm (L.coarse hQ u v)
  constructor
  · exact (L.structural (hQ.ident .unit)).widen (by linarith only [L.pos])
  · have h := Q.price_trace γ .unit (1 : Matrix Unit Unit (Local p))
    rw [show Matrix.trace (1 : Matrix Unit Unit (Local p)) = 1 by simp,(ν p).map_one] at h
    exact h.trans (le_add_of_nonneg_left (WithTop.coe_nonneg.mpr (by linarith only [L.pos])))

end LeanK6.Divisibility
