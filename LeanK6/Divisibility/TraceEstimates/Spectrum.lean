/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/- The trace formula, the diagonal multiplicity block and the nonnegativity of eigenvalue
valuations. -/
module
public import LeanK6.Divisibility.TraceEstimates.Words
public import LeanK6.Divisibility.DiagonalAction.ChangeOfBasis
public import LeanK6.Divisibility.DiagonalAction.TraceDualElement
public import LeanK6.Divisibility.DiagonalAction.ActionTagBend
public import LeanK6.Divisibility.DiagonalAction.ActionExterior

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.PartialTrace LeanK6.TracePairing LeanK6.LocalBridge
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

section Casimir

variable {F : Type} [Field F] [CharZero F] {n : ℕ} {d m : Fin n → ℕ}
  (hd : ∀ i, NeZero (d i)) {x : Slot (BlockIx d) → F}
  (tr : EndComparison.TraceIdentity m x)
  (hT : CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m)
    (bent (TraceBounds.diagonal m x)))

include hd tr hT in
/-- Theorem 7.3, p. 34. For any trace-dual bases of End_C(V),
T = N ∑ fⱼ ⊠ gⱼ. The pairing is weighted by dᵢ on the i-th multiplicity
block. The trace identity uses β, the simple-pair decomposition of B
and the representing isomorphism. -/
theorem trace_dual_formula {I : Type} [Fintype I]
    {u : Basis I F (Blocks (SimpleCoord m) F)} {v : I → Blocks (SimpleCoord m) F}
    (h : TraceDual (fun i => (d i : F)) u v) :
    bent (TraceBounds.diagonal m x) =
      (((∑ i, d i ^ 2 : ℕ) : F)) •
        ∑ j, amplify (SimpleCoord d) (u j) ⊗ₖ amplify (SimpleCoord d) (v j) := by
  have dual := EndComparison.duality_of_blocks hd h
  have e := EndComparison.end_trace_dual_formula tr hT dual
  simpa only [Basis.map_apply, EndComparison.blockEquiv_apply] using e

include hd tr hT in
/-- The J ⊠ J multiplicity block of T is N/d_J times the flip. The formula holds on every
simple coordinate pair (u,v). -/
theorem diagonal_block (J : Fin n) (u v : SimpleCoord d J) :
    slice (SimpleCoord d) (bent (TraceBounds.diagonal m x)) ⟨J,u⟩ ⟨J,v⟩ =
      (((∑ i, d i ^ 2 : ℕ) : F) / (d J : F)) • swapMatrix (SimpleCoord m J) F := by
  let w (i : Fin n) := (d i : F)
  have hw (i : Fin n) : w i ≠ 0 := Nat.cast_ne_zero.mpr (hd i).out
  rw [trace_dual_formula hd tr hT (multiplicityUnit_dual (m:=m) w hw),slice_amplified_sum]
  exact summed_units_fold (m:=m) w _ J

include hd tr hT in
/-- A nonzero multiplicity supplies a nonzero fixed vector of the flip.
Commutation with the matrix units puts it in the whole representation. -/
theorem ratio_is_eigenvalue (J : Fin n) (hm : 0 < m J) :
    ∃ v : Coord d m × Coord d m → F, v ≠ 0 ∧
      bent (TraceBounds.diagonal m x) *ᵥ v =
        (((∑ i, d i ^ 2 : ℕ) : F) / (d J : F)) • v := by
  have hj : (d J : F) ≠ 0 := Nat.cast_ne_zero.mpr (hd J).out
  exact raw_eigenvector hT (anchor hd J) ⟨0,hm⟩ hj
    ((local_iff hj _).mpr (diagonal_block hd tr hT J (anchor hd J) (anchor hd J)))

end Casimir

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {d m : Fin n → ℕ}
local notation "K" => Local p

/-- The same real lower bound for all entries of all powers in a fixed basis. -/
def BoundedEntries {I : Type} [Fintype I] [DecidableEq I] (T : Matrix I I (Local p)) : Prop :=
  ∃ c : ℝ, ∀ j : ℕ, Central.Bound (c : WithTop ℝ) (T ^ j)

section Powers

variable {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {M : Forgotten b hb} {X : Tag b hb} {T : Matrix X.V X.V (Local p)}

/-- s_E(Tᵐ) ≥ 0 follows directly by composition, also for m = 0. -/
theorem power_integral (R : M.Ribbon hs) (hT : Bound M X X T 0) (m : ℕ) :
    Bound M X X (T ^ m) 0 := by
  induction m with
  | zero => rw [pow_zero]; exact R.ident _
  | succ m ih => rw [pow_succ]; exact ih.after hT

theorem power_entries_in_basis (R : M.Ribbon hs) (hT : Bound M X X T 0)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : X.V ≃ I) (p₀ : Matrix J I K) (i₀ : Matrix I J K)
    (hpi : p₀ * i₀ = 1) (hip : i₀ * p₀ = 1) :
    BoundedEntries (p₀ * Matrix.reindexAlgEquiv K K e T * i₀) := by
  let E := Matrix.reindexAlgEquiv K K e
  let A : arrows X.act X.act →ₗ[K] Matrix J J K :=
    { toFun := fun t => p₀ * E t.val * i₀
      map_add' := by
        intro a b
        erw [Submodule.coe_add,map_add,Matrix.mul_add,Matrix.add_mul]
        rfl
      map_smul' := by
        intro c t
        rw [Submodule.coe_smul_of_tower,map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  have inj : Function.Injective A := by
    have left (t : arrows X.act X.act) : i₀ * A t * p₀ = E t.val := by
      change i₀ * (p₀ * E t.val * i₀) * p₀ = _
      erw [← Matrix.mul_assoc,← Matrix.mul_assoc,hip,Matrix.one_mul,
        Matrix.mul_assoc,hip,Matrix.mul_one]
    intro a b e'
    exact Subtype.ext (E.injective ((left a).symm.trans
      ((congrArg (fun z => i₀ * z * p₀) e').trans (left b))))
  obtain ⟨c,hc⟩ := Central.distance (M.norm X.form X.form) A inj
  refine ⟨-c,fun m => ?_⟩
  rw [EndComparison.conjugate_pow p₀ i₀ hpi hip,← map_pow]
  obtain ⟨h,hg⟩ := power_integral R hT m
  exact fun i j => (hc ⟨T^m,h⟩).mono (le_add_of_nonneg_right hg) i j

end Powers

/-- Theorem 7.3, final paragraph. Apply Tᵐ to an eigenvector and
use a nonzero coordinate. This also works for the eigenvalue 0. -/
theorem eigenvalues_nonnegative {I : Type} [Fintype I] [DecidableEq I]
    {T : Matrix I I (Local p)} (bounded : BoundedEntries T)
    {a : Local p} {v : I → Local p} (hv : v ≠ 0) (he : T *ᵥ v = a • v) :
    0 ≤ ν p a := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp ((ν p).ne_top_iff.mpr hi)
  obtain ⟨c,hc⟩ := bounded
  obtain ⟨d,hd⟩ := Central.common_lower (fun j => ν p (v j))
  have powers (k : ℕ) : (T ^ k) *ᵥ v = a ^ k • v := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_smul]; exact Matrix.one_mulVec v
    | succ k ih =>
      rw [pow_succ]
      exact (Matrix.mulVec_mulVec v (T ^ k) T).symm.trans (by
        rw [he,Matrix.mulVec_smul,ih,smul_smul,pow_succ'])
  refine nonnegative_of_bounded (fun _ => ↑(c + -d - r)) _ ?_ ⟨_,fun _ => le_rfl⟩
  intro k
  have h : ↑(c + -d) ≤ ν p (((T ^ (k+1)) *ᵥ v) i) := by
    rw [WithTop.coe_add]
    apply value_sum
    intro j _
    rw [AddValuation.map_mul]
    exact add_le_add (hc _ i j) (hd j)
  rw [powers,Pi.smul_apply,smul_eq_mul,AddValuation.map_mul,AddValuation.map_pow] at h
  apply (WithTop.add_le_add_iff_right ((ν p).ne_top_iff.mpr hi)).mp
  rwa [← hr,← WithTop.coe_add,sub_add_cancel,hr]

theorem natural_value (n : ℕ) (h : n ≠ 0) :
    ν p (n : K) = ↑(n.factorization p : ℝ) := by
  have hn := normalized_finitePart (ν p) (Fact.out : p.Prime) (ν_prime p)
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp
    ((ν p).ne_top_iff.mpr (Nat.cast_ne_zero.mpr h))
  rw [← hn.nat n h,finitePart,← hr,WithTop.untopD_coe]

/-- Combine the two facts about the same operator in the original valuation. -/
theorem dimension_value (hd : ∀ i, NeZero (d i)) {x : Slot (BlockIx d) → Local p}
    (tr : EndComparison.TraceIdentity m x)
    (hT : CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m)
      (bent (TraceBounds.diagonal m x)))
    (bounded : BoundedEntries (bent (TraceBounds.diagonal m x)))
    (J : Fin n) (hm : 0 < m J) :
    ν p (d J : K) ≤ ν p (((∑ i, d i ^ 2 : ℕ) : K)) := by
  obtain ⟨v,hv,he⟩ := ratio_is_eigenvalue hd tr hT J hm
  have hν := eigenvalues_nonnegative bounded hv he
  have h := add_le_add_left hν (ν p (d J : K))
  rw [zero_add,← AddValuation.map_mul,div_mul_cancel₀ _
    (Nat.cast_ne_zero.mpr (hd J).out)] at h
  exact h

/-- Translate ν(dⱼ) ≤ ν(N) to the exponents in the factorization. -/
theorem valuation_of_ratio (hd : ∀ i, NeZero (d i)) {x : Slot (BlockIx d) → Local p}
    (tr : EndComparison.TraceIdentity m x)
    (hT : CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m)
      (bent (TraceBounds.diagonal m x)))
    (bounded : BoundedEntries (bent (TraceBounds.diagonal m x)))
    (J : Fin n) (hm : 0 < m J) :
    (d J).factorization p ≤ (∑ i, (d i)^2).factorization p := by
  have hv := dimension_value hd tr hT bounded J hm
  have hj := (hd J).out
  have hN : (∑ i, d i ^ 2 : ℕ) ≠ 0 := by
    rw [← card_blockIx]
    exact (Fintype.card_pos_iff.mpr ⟨⟨J,anchor hd J,anchor hd J⟩⟩).ne'
  rw [natural_value _ hj,natural_value _ hN,WithTop.coe_le_coe] at hv
  exact Nat.cast_le.mp hv

section Bending

attribute [local implicit_reducible] Tag.prod Tag.unit Letter.tensor Letter.empty
  LeanK6.Flag.TensorSlots.State.contra

variable {E : Type} [Ring E] [HopfAlgebra (Local p) E]
  {be : Basis (BlockIx d × BlockIx d) (Local p) E}
  {hbe : Fits be (times (matrixTable d) (matrixTable d))}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E))}

/-- Theorem 7.3, p. 33. Insert the two structural coevaluations around
R₀ to construct T. Use s_E(T) ≥ 0 both to obtain an equivariant operator
and to place all powers in the unit ball. The identification of the
second factor uses the opposite tensor order. -/
theorem bend_in_basis {M : Forgotten be hbe} (R : M.Ribbon hs)
    (x : Slot (BlockIx d) → Local p) (hx : Valid (matrixTable d) x)
    (he : read be = grid x (cop x))
    {I : Type} [Fintype I] [DecidableEq I] (A : Action (matrixTable d) K I)
    (P Q : Tag be hbe) (ep : P.V ≃ I) (eq : Q.V ≃ I)
    (hP : ∀ a c i j, P.act.mat (a,c) i j = counit x c * A.mat a (ep i) (ep j))
    (hQ : ∀ a c i j, Q.act.mat (a,c) i j = counit x a * A.mat c (eq i) (eq j))
    (R₀ : Matrix Unit (P.bent hs Q).V (Local p))
    (hsup : Bound M (P.bent hs Q) (Tag.unit be hbe) R₀ 0)
    (F : Matrix (I × I) (I × I) K)
    (hR : ∀ a b c d', R₀ () ((a,b),(c,d')) = F (ep a,eq d') (ep b,eq c))
    (proj : Matrix (Coord d m) I K) (incl : Matrix I (Coord d m) K)
    (hp : proj ∈ arrows A (actionOnBlocks K d m))
    (hi : incl ∈ arrows (actionOnBlocks K d m) A)
    (hpi : proj * incl = 1) (hip : incl * proj = 1)
    (hF : (proj ⊗ₖ proj) * F * (incl ⊗ₖ incl) = bent (TraceBounds.diagonal m x)) :
    CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m)
      (bent (TraceBounds.diagonal m x)) ∧
      BoundedEntries (bent (TraceBounds.diagonal m x)) := by
  let T : Matrix (P.V × Q.V) (P.V × Q.V) K :=
    Statements.Fusion.RepCat.mat (DiagonalAction.wordBend hs P Q R₀ hsup.good)
  have hT : Bound M (P.prod Q) (P.prod Q) T 0 :=
    DiagonalAction.wordBend_bound hs P Q R R₀ hsup
  let e := Matrix.reindexAlgEquiv K K (ep.prodCongr eq)
  have ht (u v : BlockIx d) : e ((P.prod Q).act.mat (u,v)) = A.mat u ⊗ₖ A.mat v :=
    exterior_action_on x hx he A.mat P Q ep eq hP hQ u v
  have heq : e T = F := by
    have mT : T = Matrix.of (fun r c : P.V × Q.V => R₀ () ((r.1,c.1),(c.2,r.2))) :=
      DiagonalAction.wordBend_mat hs P Q R₀ hsup.good
    rw [mT]
    ext ⟨a,b⟩ ⟨c,d'⟩
    change R₀ () ((ep.symm a,ep.symm c),(eq.symm d',eq.symm b)) = F (a,b) (c,d')
    rw [hR]
    simp
  rw [← hF,← heq]
  refine ⟨EndComparison.commute_after_change A proj incl hp hi (e T) ?_,
    power_entries_in_basis R hT (ep.prodCongr eq) (proj ⊗ₖ proj) (incl ⊗ₖ incl) ?_ ?_⟩
  · intro u v
    rw [← ht u v,← map_mul,← map_mul]
    exact congrArg e (hT.good (u,v))
  · rw [← Matrix.mul_kronecker_mul,hpi,Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul,hip,Matrix.one_kronecker_one]

end Bending

theorem valuation_for_word [hd : ∀ i, NeZero (d i)]
    {H E : Type} [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
    {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=H)))
    {be : Basis (BlockIx d × BlockIx d) (Local p) E}
    (hbe : Fits be (times (matrixTable d) (matrixTable d)))
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=E)))
    (he : read be = grid (read b) (cop (read b)))
    {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
    (A : ∀ Y : Letter.{0} (times (matrixTable d) (matrixTable d)) (read be),
      Cover hb hs he Y)
    {M : Forgotten be hbe} (RM : M.Ribbon hse)
    (carry : Cover.Carries be hbe Q A M)
    (allWords : ∀ Y : Tag b hb, Bound M (tagPad be hbe hs he Y) (Tag.unit be hbe)
      (Matrix.of fun (_ : Unit) v => ptr (Plank.orbit (read b) Y.act) v) 0)
    (V : Tag b hb) :
    ∀ J : Fin n, V.act.mat ⟨J,0,0⟩ ≠ 0 →
      (d J).factorization p ≤ (∑ i, (d i)^2).factorization p := by
  let P := Tag.outL (hbe:=hbe) hs he V
  let Q' := Tag.outR (hbe:=hbe) hs he V
  let ep : P.V ≃ V.V := Equiv.prodPUnit _
  let eq : Q'.V ≃ V.V := Equiv.punitProd _
  let X := P.bent hse Q'
  have hA := Tag.display_input hs hbe hse he V R A
  let U := (V.contra hs).prod V
  let e : X.V ≃ U.V × U.V := bendPack V.V
  have hX : perm K e ∈ arrows X.act (tagPad be hbe hs he U).act :=
    (Cover.Allows.arrow be hA).1
  let F : Matrix Unit X.V (Local p) :=
    Statements.Fusion.RepCat.mat (DiagonalAction.presentedTrace b hb hs be hbe he U hse X e hX)
  have hmat : F = Matrix.of (fun (_ : Unit) z => ptr (Plank.orbit (read b) U.act ∘ e) z) :=
    DiagonalAction.presentedTrace_mat b hb hs be hbe he U hse X e hX
  have hF : Bound M X (Tag.unit be hbe) F 0 := by
    rw [hmat]
    exact lemma_7_2_compatible be hbe A carry allWords X U e hA
  have hP (a c : BlockIx d) (i j : P.V) : P.act.mat (a,c) i j =
      counit (read b) c * V.act.mat a (ep i) (ep j) :=
    DiagonalAction.left_factor b hb hs be hbe he V a c i j
  have hQ (a c : BlockIx d) (i j : Q'.V) : Q'.act.mat (a,c) i j =
      counit (read b) a * V.act.mat c (eq i) (eq j) :=
    DiagonalAction.right_factor b hb hs be hbe he V a c i j
  have hT (a b' : P.V) (c d' : Q'.V) : F () ((a,b'),(c,d')) =
      EndComparison.traceTurn (read b) U.act.mat (ep a,eq d') (ep b',eq c) := by
    rw [hmat]
    exact (EndComparison.traceTurn_apply (V:=V.V) (read b) U.act.mat
      (ep a) (eq d') (ep b') (eq c)).symm
  let D := fun j => cut _ (V.act.pieces.idem j)
  have hdiag := EndComparison.conjugate_diagonal b hb V.act
    (leave V.act D) (enter V.act D) (leave_mem V.act D) (enter_mem V.act D) (leave_enter V.act D)
  obtain ⟨comm,bounded⟩ := bend_in_basis RM (read b) (read_valid b hb)
    he V.act P Q' ep eq hP hQ F hF (EndComparison.traceTurn (read b) U.act.mat) hT
    (leave V.act D) (enter V.act D) (leave_mem V.act D) (enter_mem V.act D)
    (leave_enter V.act D) (enter_leave V.act D) hdiag
  have tr := EndComparison.trace_identity (m:=mult V.act D) b hb hs be hbe he hse
  exact fun J hJ => valuation_of_ratio hd tr comm bounded J (pos V.act D J hJ)

/-- Apply the valuation estimate for all words, then use dominance to
choose a word containing the given simple J. -/
theorem realized_of_cost (estimate : PartialTraceEstimate) (cost : CostInput)
    [hd : ∀ i, NeZero (d i)]
    {H E : Type} [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
    {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=H)))
    {be : Basis (BlockIx d × BlockIx d) (Local p) E}
    (hbe : Fits be (times (matrixTable d) (matrixTable d)))
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=E)))
    (he : read be = grid (read b) (cop (read b)))
    (split : E ≃ₐ[Local p] SplitAlg (Local p) (tensorSizes d d))
    (hg : ∃ x : Slot (BlockIx d) → AlgebraicClosure ℚ,
      Valid (matrixTable d) x ∧ read b = scalarEmbedding p ∘ x)
    (J : Fin n) : (d J).factorization p ≤ (∑ i, (d i)^2).factorization p := by
  obtain ⟨Q,R⟩ := cost b hb hs _ rfl hg
  obtain ⟨M,RM,⟨A,carry⟩,allWords⟩ := estimate be hbe (he:=he) R hse split
  have each := valuation_for_word hs hbe hse he R A RM carry allWords
  obtain ⟨V,hV⟩ := exists_word_meeting (hb:=hb) hs J
  exact each V J hV

end LeanK6.Divisibility
