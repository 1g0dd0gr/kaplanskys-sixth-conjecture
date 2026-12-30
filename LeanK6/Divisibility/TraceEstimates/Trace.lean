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
public import LeanK6.Divisibility.DiagonalAction.ActionTrace
public import LeanK6.Divisibility.TraceEstimates.Prices
public import LeanK6.Divisibility.ProductCategories.RepDominance
public import LeanK6.Divisibility.ProductActions.RDStage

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
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {N : ℕ} {Q : Central b hb N}

local notation "K" => Local p

section Resolution

variable {l : ℕ} {r : Fin l → ℕ} [∀ i, NeZero (r i)]
  {z : Slot (BlockIx r) → Local p}
  {G : Generators (matrixTable d) (read b) (matrixTable r)}
  (Q : Central b hb N) (γ : Block.Realizes.{0} G z) (Y : Tag b hb)

open CategoryTheory MonoidalCategory LeanK6.Statements.Fusion
open DiagonalAction

variable (be : Basis (BlockIx d × BlockIx d) (Local p) E)
  (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b)))

local notation "B₀" => DiagonalAction.diagonal b hb be hbe
local notation "L₀" => DiagonalAction.operator b hb hs be hbe he
local notation "δ" => DiagonalAction.externalSplit b hb be hbe
local notation "V₀" => General.rep b hb Y.act

def cellInclusion (a : Q.Cell γ Y.form) : General.rep b hb (basic (hb:=hb) γ a.1).act ⟶ V₀ :=
  morphism b hb (basic (hb:=hb) γ a.1).act Y.act
    (TraceBounds.Center.col (γ.actF Y.obj) (Q.cuts γ Y.form) a) (Q.col_mem γ Y.form a).1

def cellProjection (a : Q.Cell γ Y.form) : V₀ ⟶ General.rep b hb (basic (hb:=hb) γ a.1).act :=
  morphism b hb Y.act (basic (hb:=hb) γ a.1).act
    (TraceBounds.Center.row (γ.actF Y.obj) (Q.cuts γ Y.form) a) (Q.row_mem γ Y.form a).1

/-- Equation (7.3) for any word Y, applied below to Y = Vᵐ.
The diagonal object is represented by the dual regular module in the
basis dual to b. Inserting the composition-dual resolution after β
identifies the maps by the representing isomorphism. -/
theorem equation_7_3 :
    L₀ V₀ = ∑ a : Q.Cell γ Y.form,
      (δ (cellInclusion Q γ Y a) (cellProjection Q γ Y a)) ▷ B₀ ≫ L₀ (General.rep b hb (basic (hb:=hb) γ a.1).act) := by
  apply resolution b hb hs be hbe he (cellInclusion Q γ Y) (cellProjection Q γ Y)
  apply RepCat.hom_ext
  rw [RepCat.mat_sum,RepCat.mat_id]
  exact TraceBounds.Center.total (γ.actF Y.obj) (Q.cuts γ Y.form)

include hs he in
/-- Precomposition of (7.3) by id ⊗ q makes the identity in the
splitting act on the word W. -/
theorem resolution_with_q (W : Tag be hbe) (q : Matrix (BlockIx d) W.V (Local p))
    (hq : Flag.TensorSlots.State.good W.act (surface b hb) q) :
    packet Y q = ∑ a : Q.Cell γ Y.form,
      packet (basic (hb:=hb) γ a.1) q *
        (splitter γ Y Q a ⊗ₖ (1 : Matrix W.V W.V K)) := by
  let π : General.rep be hbe W.act ⟶ B₀ := morphism be hbe W.act (surface b hb) q hq
  have h := resolution_precomp b hb hs be hbe he (cellInclusion Q γ Y) (cellProjection Q γ Y)
    (equation_7_3 (hs:=hs) Q γ Y be hbe he) π
  have e := congrArg RepCat.mat h
  simp only [RepCat.mat_sum,RepCat.mat_comp,RepCat.mat_whiskerLeft,RepCat.mat_whiskerRight,
    split_matrix,operator_matrix] at e
  exact e

end Resolution

variable (be : Basis (BlockIx d × BlockIx d) (Local p) E)
  (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  {he : read be = grid (read b) (cop (read b))}
  (R : Q.Ribbon hs)
  (A : ∀ U : Letter.{0} (times (matrixTable d) (matrixTable d)) (read be),
    Cover hb hs he U)

variable {l : ℕ} {r : Fin l → ℕ} [∀ i, NeZero (r i)]
  {z : Slot (BlockIx r) → Local p}
  {G : Generators (matrixTable d) (read b) (matrixTable r)}
  (γ : Block.Realizes.{0} G z)

include R γ in
/-- The uniform bound for Aₘ in Lemma 7.2. Choose the lower bound c
for the finite list indexed by simples before choosing m. The dual rows
cost at most ν(N²) independently of m. The iteration uses nested β with
the reversed second tensor order. -/
theorem uniform_7_2 {M : Forgotten be hbe} (carry : Cover.Carries be hbe Q A M)
    (X W : Tag be hbe) (Y : Tag b hb) (P : X.V ≃ Y.V × Y.V)
    (hP : (Cover.assign be hbe A X.form).Allows Q
      (Tile.flat be hs he Y.form) 0 (perm K P))
    (q : Matrix (BlockIx d) W.V (Local p)) (j : Matrix W.V (BlockIx d) (Local p))
    (hq : Flag.TensorSlots.State.good W.act (surface b hb) q)
    (hj : Flag.TensorSlots.State.good (surface b hb) W.act j) :
    ∃ c : ℝ, ∀ k, Bound M (X.prod (seq X W k)) W
        (j * front X W (Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P)) q k) c := by
  obtain ⟨c,hc⟩ := fixed_endpoints be hbe (hs:=hs) (he:=he) W q j hq hj M (basic (hb:=hb) γ)
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp
    ((ν p).ne_top_iff.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Q.hN)))
  refine ⟨c + -v,fun k => ?_⟩
  have hf : perm K P ∈ arrows X.act (tagPad be hbe hs he Y).act :=
    (Cover.Allows.arrow be hP).1
  rw [DiagonalAction.iterate_coordinates b hb hs be hbe he X W Y P hf q hq k]
  exact packet_price γ (grow Y k) be hbe R A W carry q j c v hv.symm hc
    (sail_free be hbe X W Y P R A hP k)
    (resolution_with_q (hs:=hs) Q γ (grow Y k) be hbe he W q hq)

include R in
omit [∀ (i : Fin n), NeZero (d i)] in
/-- For the specified presentation of X_(F Y) the identification of the external product
is the identity. -/
theorem diagonal_input (Y : Tag b hb) :
    (Cover.assign be hbe A (tagPad be hbe hs he Y).form).Allows Q
      (Tile.flat be hs he Y.form) 0 (perm K (Equiv.refl (Y.V × Y.V))) := by
  have k : perm K (Equiv.refl (Y.V × Y.V)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rfl
  rw [assign_tagPad,k]
  exact Cover.identity be (R:=R) _


open CategoryTheory LeanK6.Statements.Fusion in
omit [∀ i, NeZero (d i)] in
theorem diagonal_retract (dom : Dominant (General.F (Local p) E)) :
    ∃ W : Tag be hbe, ∃ (q : Matrix (BlockIx d) W.V (Local p)) (i : Matrix W.V (BlockIx d) (Local p)),
      Flag.TensorSlots.State.good W.act (surface b hb) q ∧
      Flag.TensorSlots.State.good (surface b hb) W.act i ∧ q * i = 1 := by
  let B := DiagonalAction.diagonal b hb be hbe
  obtain ⟨X,⟨r⟩⟩ := dom B
  let W : Tag be hbe := ⟨letterOf be hbe X,.atom _⟩
  let q : X.1 ⟶ B := r.r
  let i : B ⟶ X.1 := r.i
  have hq := (mem_arrows be hbe _ _ _).mpr (RepCat.maps q)
  have hi := (mem_arrows be hbe _ _ _).mpr (RepCat.maps i)
  rw [show toAct be hbe B.ρ = surface b hb from DiagonalAction.diagonal_act b hb be hbe] at hq hi
  refine ⟨W,RepCat.mat q,RepCat.mat i,hq,hi,?_⟩
  exact congrArg RepCat.mat (show i ≫ q = 𝟙 B from r.retract)

include R in
/-- Lemma 7.2 for one system of product norms satisfying (7.1) and (6.2).
The same norms work on X_(F Y) for every word Y. -/
theorem lemma_7_2_of_carries (iteration : IterateEstimate)
    {hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E))}
    (dom : Statements.Fusion.Dominant (General.F (Local p) E))
    {M : Forgotten be hbe} (hM : M.Ribbon hse) (carry : Cover.Carries be hbe Q A M)
    (lifts : General.Lifts hse M) :
    ∀ Y : Tag b hb, Bound M (tagPad be hbe hs he Y) (Tag.unit be hbe)
      (Matrix.of fun (_ : Unit) v => ptr (orbit (read b) Y.act) v) 0 := by
  have : Nontrivial H := (Bialgebra.counitAlgHom (Local p) H).toRingHom.domain_nontrivial
  have : Nonempty (BlockIx d) := by
    let := Module.Finite.of_basis b
    apply Fintype.card_pos_iff.mp
    exact lt_of_lt_of_eq Module.finrank_pos (DiagonalAction.diagonal_dimension b hb be hbe).1.symm
  obtain ⟨l,r,hr,u,z,γ⟩ := Block.split.{0} b hb hs
  obtain ⟨W,q,i,hq,hi,hqi⟩ := diagonal_retract be hbe (hb := hb) dom
  intro Y
  let X := tagPad be hbe hs he Y
  let L := orbit (read b) Y.act
  have hL := DiagonalAction.operator_arrow b hb hs be hbe he Y
  refine partial_bound X W q i L (DiagonalAction.trace_arrow b hb hs be hbe he hse Y) ?_ ?_
  · exact fun k _ => iteration hM lifts X W (surface b hb) L q i hL hq hi hqi k
  · exact uniform_7_2 be hbe R A γ carry X W Y (Equiv.refl _)
      (diagonal_input be hbe R A Y) q i hq hi

include R in
/-- Lemma 7.2. Choose the product norms once, before the word Y.
The witness for (7.1) is kept for changes of presentation in §7.3. -/
theorem lemma_7_2 (products : ProductNorms) (iteration : IterateEstimate)
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))
    {m : ℕ} {s : Fin m → ℕ} (e : E ≃ₐ[Local p] SplitAlg (Local p) s) :
    ∃ M : Forgotten be hbe, M.Ribbon hse ∧
      (∃ A : ∀ U : Letter.{0} (times (matrixTable d) (matrixTable d)) (read be),
        Cover hb hs he U, Cover.Carries be hbe Q A M) ∧
      ∀ Y : Tag b hb, Bound M (tagPad be hbe hs he Y) (Tag.unit be hbe)
        (Matrix.of fun (_ : Unit) v => ptr (orbit (read b) Y.act) v) 0 := by
  let A : ∀ W : Letter.{0} (times (matrixTable d) (matrixTable d)) (read be), Cover hb hs he W :=
    fun W => Classical.choice (Cover.cover_exists be hbe hse W)
  have dom := ProductCenter.productDominant b hb hs be hbe he hse
  obtain ⟨M,hM,carry,lifts⟩ := products be hbe Q A hse R e dom
  exact ⟨M,hM,⟨A,carry⟩,lemma_7_2_of_carries be hbe R A iteration dom hM carry lifts⟩

omit [∀ (i : Fin n), NeZero (d i)] in
/-- Use the bound for X_(F Y) in any compatible coordinates, with the same M. -/
theorem lemma_7_2_compatible {M : Forgotten be hbe} (carry : Cover.Carries be hbe Q A M)
    (allWords : ∀ Y : Tag b hb, Bound M (tagPad be hbe hs he Y) (Tag.unit be hbe)
      (Matrix.of fun (_ : Unit) v => ptr (orbit (read b) Y.act) v) 0)
    (X : Tag be hbe) (Y : Tag b hb) (P : X.V ≃ Y.V × Y.V)
    (hP : (Cover.assign be hbe A X.form).Allows Q
      (Tile.flat be hs he Y.form) 0 (perm K P)) :
    Bound M X (Tag.unit be hbe)
      (Matrix.of fun (_ : Unit) v => ptr (orbit (read b) Y.act ∘ P) v) 0 := by
  have h : Bound M X (tagPad be hbe hs he Y) (perm K P) 0 := by
    apply carry
    rw [assign_tagPad]
    exact hP
  erw [ptr_perm (orbit (read b) Y.act) P]
  exact (allWords Y).before h

include R in
/-- The all-word bound from §§6.1 and 7.1. -/
theorem lemma_7_2_all
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))
    {m : ℕ} {s : Fin m → ℕ} (e : E ≃ₐ[Local p] SplitAlg (Local p) s) :
    ∃ M : Forgotten be hbe, M.Ribbon hse ∧
      ∀ Y : Tag b hb, Bound M (tagPad be hbe hs he Y) (Tag.unit be hbe)
        (Matrix.of fun (_ : Unit) v => ptr (orbit (read b) Y.act) v) 0 := by
  obtain ⟨M,hM,-,h⟩ := lemma_7_2 be hbe (he:=he) R Argument.products (@proposition_7_1) hse e
  exact ⟨M,hM,h⟩

/-- The product norms and the bound for all words are obtained together. -/
def PartialTraceEstimate : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H E : Type}
    [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {N : ℕ} {Q : Central b hb N}
    (be : Basis (BlockIx d × BlockIx d) (Local p) E)
    (hbe : Fits be (times (matrixTable d) (matrixTable d)))
    {he : read be = grid (read b) (cop (read b))}
    (_R : Q.Ribbon hs)
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))
    {m : ℕ} {s : Fin m → ℕ} (_e : E ≃ₐ[Local p] SplitAlg (Local p) s),
    ∃ M : Forgotten be hbe, M.Ribbon hse ∧
      (∃ A : ∀ U : Letter.{0} (times (matrixTable d) (matrixTable d)) (read be),
        Cover hb hs he U, Cover.Carries be hbe Q A M) ∧
      ∀ Y : Tag b hb, Bound M (tagPad be hbe hs he Y) (Tag.unit be hbe)
        (Matrix.of fun (_ : Unit) v => ptr (orbit (read b) Y.act) v) 0

/-- Lemma 6.1 and Proposition 7.1 supply the two estimates in Lemma 7.2. -/
theorem Argument.partial_traces (products : ProductNorms) (iteration : IterateEstimate) :
    PartialTraceEstimate := by
  intro p hp H E _ _ _ _ n d _ b hb hs N Q be hbe he R hse m s e
  exact lemma_7_2 be hbe R products iteration hse e

end LeanK6.Divisibility
