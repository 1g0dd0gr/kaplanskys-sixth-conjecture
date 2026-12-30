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
The individual bounds in the proof of Lemma 7.2, including the exact
value of the dual norm on rows and the equality r(b*) = r(b).
-/
module
public import LeanK6.Divisibility.DiagonalAction.Padding
public import LeanK6.TensorNorms.SimultaneousBounds.Bends

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center LeanK6.TraceBounds.Plank
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
  {n : ℕ} {d : Fin n → ℕ}
  {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {N : ℕ} {Q : Central b hb N}

local notation "K" => Local p

section Duality

variable (R : Q.Ribbon hs) {U V : Letter.{0} (matrixTable d) (read b)}
  (u : Form b hb U) (v : Form b hb V)

include R in
theorem dual_column {F : Matrix V.V U.V (Local p)} (hf : F ∈ Maps U V)
    (hg : Fᵀ ∈ Maps (Flag.TensorSlots.State.contra b hb hs V) (Flag.TensorSlots.State.contra b hb hs U)) :
    Q.r (v.dual hs) (u.dual hs) ⟨Fᵀ,hg⟩ = Q.r u v ⟨F,hf⟩ := by
  exact (SimpleWords.simultaneous Q R).transpose_isometry u v ⟨F,hf⟩

end Duality

section Rows

variable {l : ℕ} {r : Fin l → ℕ} [∀ i, NeZero (r i)]
  {z : Slot (BlockIx r) → Local p}
  {G : Generators (matrixTable d) (read b) (matrixTable r)}
  (Q : Central b hb N) (γ : Block.Realizes.{0} G z) (Y : Tag b hb)

/-- The simple summand has dimension r i. In the composition-dual
bases the trace functional of the row is r i times the dual column. -/
theorem row_sharp (a : Q.Cell γ Y.form) :
    Orthogonal.dual (ν p) (Q.r (.atom (γ.simpF a.1)) Y.form)
      (γ.traceEquiv Y.obj (Q.cuts γ Y.form) a.1 ⟨_,Q.row_mem γ Y.form a⟩) =
        ν p (r a.1 : Local p) := by
  let D := Q.cuts γ Y.form
  let R := γ.actF Y.obj
  let i := a.1
  let v : Form b hb _ := .atom (γ.simpF i)
  let f := Split.proj R D i a.2
  have eq (g : Split.Columns R i) :
      γ.traceEquiv Y.obj D i (γ.rp Y.obj i f) (γ.cp Y.obj i g) =
        Split.traceEquiv R D i f g := by
    rw [γ.traceEquiv_apply,Split.trace_apply]
    rfl
  have hc := (Q.colNorm γ Y.form i).dual_iff (local_balls p) (ν_surjective p)
  have hm := (Q.norm v Y.form).dual_iff (local_balls p) (ν_surjective p)
  have dual : Orthogonal.dual (ν p) (Q.r v Y.form)
      (γ.traceEquiv Y.obj D i (γ.rp Y.obj i f)) =
      Orthogonal.dual (ν p) (Q.colPrice γ Y.form i) (Split.traceEquiv R D i f) := by
    apply le_antisymm
    · apply (hc _ _).mpr
      intro g
      rw [← eq]
      exact (hm _ _).mp le_rfl (γ.cp Y.obj i g)
    · apply (hm _ _).mpr
      intro y
      obtain ⟨g,rfl⟩ := (γ.cp Y.obj i).surjective y
      rw [eq]
      exact (hc _ _).mp le_rfl g
  have b := Q.cuts_onb γ Y.form i
  refine dual.trans ?_
  unfold f
  rw [← Split.rowBasis_apply,Split.traceEquiv,weighted_row,b.dualBasis.norm.smul,
    b.dualBasis.unit,add_zero]

theorem row_gap (a : Q.Cell γ Y.form) :
    ν p (r a.1 : Local p) ≤ (2 : ℕ) • ν p (N : Local p) +
      Q.r Y.form (.atom (γ.simpF a.1)) ⟨_,Q.row_mem γ Y.form a⟩ := by
  let D := Q.cuts γ Y.form
  have h := Q.gap (.atom (γ.simpF a.1)) Y.form
    (γ.traceEquiv Y.obj D a.1) (γ.traceEquiv_apply Y.obj D a.1)
  have hv := h.upper ⟨_,Q.row_mem γ Y.form a⟩
  rw [← row_sharp Q γ Y a]
  simpa only [D,sq,(ν p).map_mul,two_nsmul] using hv

variable {Q}
  (be : Basis (BlockIx d × BlockIx d) (Local p) E)
  (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  {he : read be = grid (read b) (cop (read b))}
  (R : Q.Ribbon hs)
  (A : ∀ U : Letter.{0} (times (matrixTable d) (matrixTable d)) (read be),
    Cover hb hs he U)
  (W : Tag be hbe)

include R in
/-- Lemma 7.2 gives a lower bound νd_Y − 2νN on the column belonging to the simple Y,
before dropping the nonnegative term νd_Y. -/
theorem splitter_price {M : Forgotten be hbe} (price : ProductComparison.Formula Q hs he M)
    (v : ℝ) (hv : ν p ((N : Local p)^2) = v) (a : Q.Cell γ Y.form) :
    Bound M (tagPad be hbe hs he Y) (tagPad be hbe hs he (basic (hb:=hb) γ a.1))
      (splitter γ Y Q a) (ν p (r a.1 : K) + ↑(-v)) := by
  have h := Simple.transpose_maps b hb hs (Q.col_mem γ Y.form a)
  have dual := dual_column R (.atom (γ.simpF a.1)) Y.form (Q.col_mem γ Y.form a) h
  rw [Q.col_value] at dual
  have hr := row_gap Q γ Y a
  rw [two_nsmul,← (ν p).map_mul,← sq,hv] at hr
  have k := add_le_add_right hr ((-v : ℝ) : WithTop ℝ)
  rw [← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at k
  obtain ⟨_,_,_,_,_,_,_,_,hm,_,_,bound,eq⟩ := ProductComparison.Padding.rectangular price R
    (Tile.pad hs Y.form) (Tile.pad hs (basic (hb:=hb) γ a.1).form)
    ⟨_,h⟩ ⟨_,Q.row_mem γ Y.form a⟩
  rw [add_comm] at k
  exact ⟨hm,((k.trans (le_add_of_nonneg_left dual.ge)).trans bound).trans_eq eq⟩

include R in
/-- After tensoring by id_W and identifying the iterated inputs, the
same lower bound still holds. -/
theorem splitter_tensor_price {M : Forgotten be hbe} (carry : Cover.Carries be hbe Q A M)
    (v : ℝ) (hv : ν p ((N : Local p)^2) = v)
    (a : Q.Cell γ Y.form) {U : Tag be hbe} {F : Matrix ((Y.V × Y.V) × W.V) U.V K}
    (hF : (Cover.assign be hbe A U.form).Allows Q (track be hbe W Y A) 0 F) :
    Bound M U ((tagPad be hbe hs he (basic (hb:=hb) γ a.1)).prod W)
      ((splitter γ Y Q a ⊗ₖ (1 : Matrix W.V W.V K)) * F) (ν p (r a.1 : K) + ↑(-v)) := by
  have price := ProductComparison.equation_7_1 carry
  have s := splitter_price γ Y be hbe R price v hv a
  have w : Bound M W W 1 0 := carry W.form W.form 0 1 ((Cover.assign be hbe A W.form).identity be R)
  exact (price.right W s w).before (displayed_cost be hbe W Y carry hF)

include R in
/-- Apply the fixed finite list of endpoint maps. Pass from the
individual bounds to the uniform bound only after composition. -/
theorem packet_price {M : Forgotten be hbe} (carry : Cover.Carries be hbe Q A M)
    (q : Matrix (BlockIx d) W.V K) (j : Matrix W.V (BlockIx d) K)
    (c v : ℝ) (hv : ν p ((N:K)^2) = v)
    (hc : ∀ i : Fin l, Bound M ((tagPad be hbe hs he (basic (hb:=hb) γ i)).prod W) W
      (j * packet (basic (hb:=hb) γ i) q) c)
    {U : Tag be hbe} {F : Matrix ((Y.V × Y.V) × W.V) U.V K}
    (hF : (Cover.assign be hbe A U.form).Allows Q (track be hbe W Y A) 0 F)
    (eq : packet Y q = ∑ a : Q.Cell γ Y.form,
      packet (basic (hb:=hb) γ a.1) q *
        (splitter γ Y Q a ⊗ₖ (1 : Matrix W.V W.V K))) :
    Bound M U W (j * (packet Y q * F)) (c + -v : ℝ) := by
  rw [eq,Matrix.sum_mul,Matrix.mul_sum,WithTop.coe_add]
  refine Finset.sum_induction _ (fun f => Bound M U W f (↑c + ↑(-v)))
    (fun _ _ => Bound.add) (Bound.zero M U W _) (fun a _ => ?_)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc]
  have g := splitter_tensor_price γ Y be hbe R A W carry v hv a hF
  have k := (hc a.1).trans g
  exact k.weaken (add_le_add_right (le_add_of_nonneg_left
    (LeanK6.Flag.nat_nonneg (ν p) (r a.1))) _)

end Rows

end LeanK6.Divisibility
