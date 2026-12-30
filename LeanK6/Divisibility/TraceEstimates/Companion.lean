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
The minimum formula for direct sums in §6.1.
-/
module
public import LeanK6.TensorNorms.Filtrations.Partial
public import LeanK6.Divisibility.TensorProducts.CoverSum

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility

open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

local notation "K" => Local p

variable {M : Forgotten b hb}

section DirectSum

variable {U V : Tag b hb} {c : WithTop ℝ}

theorem sum_bound {I : Type} (s : Finset I) (f : I → Matrix V.V U.V K)
    (h : ∀ i, Bound M U V (f i) c) : Bound M U V (∑ i ∈ s, f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Bound.zero _ _ _ _
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- The data used in the direct sum argument. This formulation also
covers X ⊗ (⊕ Uᵢ), without equating it to the different object ⊕ (X ⊗ Uᵢ). -/
structure Splitting (M : Forgotten b hb) (U : Tag b hb) {m : ℕ} (S : Fin m → Tag b hb) where
  inc : ∀ i, Matrix U.V (S i).V K
  proj : ∀ i, Matrix (S i).V U.V K
  inc_cost : ∀ i, Bound M (S i) U (inc i) 0
  proj_cost : ∀ i, Bound M U (S i) (proj i) 0
  same : ∀ i, proj i * inc i = 1
  other : ∀ {i j}, j ≠ i → proj i * inc j = 0
  total : ∑ i, inc i * proj i = 1

variable {m n : ℕ} {S : Fin m → Tag b hb} {T : Fin n → Tag b hb}

/-- The minimum formula in §6.1, including empty sums and zero maps.
The proof composes both ways with the integral inclusions and projections. -/
theorem block_min (D : Splitting M U S) (E : Splitting M V T)
    (f : Matrix V.V U.V K) (hf : f ∈ arrows U.act V.act) :
    M.rate U.form V.form f =
      Finset.univ.inf fun j => Finset.univ.inf fun i =>
        M.rate (S i).form (T j).form (E.proj j * (f * D.inc i)) := by
  apply eq_of_forall_le_iff
  intro a
  simp only [Finset.le_inf_iff,Finset.mem_univ,forall_const]
  have h : Bound M U V f (M.rate U.form V.form f) :=
    Forgotten.Cost.exact_rate M _ _ hf
  constructor
  · intro ha j i
    exact Forgotten.Cost.bound ((E.proj_cost j).after ((h.weaken ha).before (D.inc_cost i)))
  · intro ha
    have e : (∑ j, ∑ i, E.inc j * (E.proj j * (f * D.inc i)) * D.proj i) = f := by
      simp only [Matrix.mul_assoc,← Matrix.mul_sum,D.total,Matrix.mul_one]
      simp only [← Matrix.mul_assoc,← Matrix.sum_mul,E.total,Matrix.one_mul]
    apply Forgotten.Cost.bound
    rw [← e]
    apply sum_bound
    intro j
    apply sum_bound
    intro i
    have h' := ((E.proj_cost j).after (h.before (D.inc_cost i))).good
    have part : Bound M (S i) (T j) (E.proj j * (f * D.inc i)) a :=
      ⟨h',(ha j i).trans_eq (M.rate_of _ _ _ h')⟩
    exact ((E.inc_cost j).after part).before (D.proj_cost i)

theorem bound_of_blocks (D : Splitting M U S) (E : Splitting M V T)
    (f : Matrix V.V U.V K) (hf : f ∈ arrows U.act V.act)
    (h : ∀ i, Bound M (S i) V (f * D.inc i) c) :
    Bound M U V f c := by
  refine ⟨hf,?_⟩
  rw [← M.rate_of _ _ _ hf,block_min D E f hf]
  simp only [Finset.le_inf_iff,Finset.mem_univ,forall_const]
  exact fun j i => Forgotten.Cost.bound ((E.proj_cost j).after (h i))

def direct (S : Fin m → Tag b hb) : Tag b hb :=
  ⟨_,.sum fun i => (S i).form⟩

def directSplit (R : M.Ribbon hs) (S : Fin m → Tag b hb) : Splitting M (direct S) S where
  inc i := insertCell (fun j => (S j).obj) i
  proj i := removeCell (fun j => (S j).obj) i
  inc_cost i := R.inc (fun j => (S j).form) i
  proj_cost i := R.proj (fun j => (S j).form) i
  same i := Site.cell_same (fun j => (S j).obj) i
  other {i j} h := Site.cell_diff (fun j => (S j).obj) i j h
  total := cells_total (fun j => (S j).obj)

def liftSplit (R : M.Ribbon hs) (X : Tag b hb) (D : Splitting M U S) :
    Splitting M (X.prod U) (fun i => X.prod (S i)) where
  inc i := lift X.V (D.inc i)
  proj i := lift X.V (D.proj i)
  inc_cost i := (D.inc_cost i).amplify R X
  proj_cost i := (D.proj_cost i).amplify R X
  same i := by
    change lift X.V (D.proj i) * lift X.V (D.inc i) = 1
    rw [← lift_mul,D.same,lift,Matrix.one_kronecker_one]
  other {i j} h := by
    change lift X.V (D.proj i) * lift X.V (D.inc j) = 0
    rw [← lift_mul,D.other h,lift,Matrix.kronecker_zero]
  total := by
    change ∑ i, lift X.V (D.inc i) * lift X.V (D.proj i) = 1
    simp only [← lift_mul]
    have e : ∑ i, lift X.V (D.inc i * D.proj i) = lift X.V (∑ i, D.inc i * D.proj i) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp [lift,Matrix.sum_apply,Finset.mul_sum]
    rw [e,D.total,lift,Matrix.one_kronecker_one]

namespace Splitting

variable (D : Splitting M U S) {A : Type}

def assemble (f : ∀ i, Matrix A (S i).V K) : Matrix A U.V K :=
  ∑ i, f i * D.proj i

theorem assemble_inc (f : ∀ i, Matrix A (S i).V K) (j : Fin m) :
    D.assemble f * D.inc j = f j := by
  rw [assemble,Matrix.sum_mul,Fintype.sum_eq_single j]
  · rw [Matrix.mul_assoc,D.same,Matrix.mul_one]
  intro i hi
  rw [Matrix.mul_assoc,D.other (Ne.symm hi),Matrix.mul_zero]

theorem assemble_good [Fintype A] [DecidableEq A] (C : Action t K A)
    (f : ∀ i, Matrix A (S i).V K) (hf : ∀ i, State.good (S i).act C (f i)) :
    State.good U.act C (D.assemble f) :=
  (arrows U.act C).sum_mem fun i _ => arrows.comp (hf i) (D.proj_cost i).good

theorem ext_columns {f g : Matrix A U.V K} (h : ∀ j, f * D.inc j = g * D.inc j) :
    f = g := by
  calc
    f = f * (∑ i, D.inc i * D.proj i) := by rw [D.total,Matrix.mul_one]
    _ = g * (∑ i, D.inc i * D.proj i) := by simp only [Matrix.mul_sum,← Matrix.mul_assoc,h]
    _ = g := by rw [D.total,Matrix.mul_one]

end Splitting

end DirectSum

namespace Companion

variable (X W : Tag b hb) {B : Type} [Fintype B] [DecidableEq B]
    (L : Matrix B (X.V × B) (Local p)) (p₀ : Matrix B W.V (Local p))
    (i : Matrix W.V B (Local p)) (k : Local p) {n : ℕ}

/-- qⱼ = λ⁻ʲ L^[j] ∘ (id ⊗ p₀). -/
def component (j : ℕ) : Matrix B (seq X W j).V K := (k^j)⁻¹ • step X W L p₀ j

omit [DecidableEq B] in
theorem component_zero : component X W L p₀ k 0 = p₀ := by
  rw [component,pow_zero,inv_one,one_smul]
  rfl

omit [DecidableEq B] in
theorem component_step (hk : k ≠ 0) (j : ℕ) :
    k • component X W L p₀ k (j+1) = L * lift X.V (component X W L p₀ k j) := by
  rw [component,component,pow_succ,_root_.mul_inv_rev,← smul_smul,smul_inv_smul₀ hk,
    lift_smul,Matrix.mul_smul]
  rfl

abbrev summands (n : ℕ) (j : Fin (n+1)) : Tag b hb := seq X W j.val

variable {P : Tag b hb} (D : Splitting M P (summands X W n))

/-- M on the individual summands of X P. It shifts the first n
summands and applies λ⁻ⁿ Aₙ₊₁ to the last one. -/
def transition (j : Fin (n+1)) : Matrix P.V (X.V × (seq X W j.val).V) K :=
  Fin.lastCases
    (motive := fun j : Fin (n+1) => Matrix P.V (X.V × (seq X W j.val).V) K)
    ((k^n)⁻¹ • ((show Matrix P.V W.V K from D.inc 0) * (i * front X W L p₀ n)))
    (fun j => k • D.inc j.succ) j

omit [DecidableEq B] in
theorem transition_cost (hk : k ≠ 0)
    (h : Bound M (X.prod (seq X W n)) W (i * front X W L p₀ n) ((n+1) • ν p k))
    (j : Fin (n+1)) :
    Bound M (X.prod (seq X W j.val)) P (transition X W L p₀ i k D j) (ν p k) := by
  induction j using Fin.lastCases with
  | last =>
    rw [transition,Fin.lastCases_last]
    have h' := ((D.inc_cost 0).after h).scale ((k^n)⁻¹)
    rw [← AddValuation.map_pow,← AddValuation.map_mul,pow_succ,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hk),one_mul] at h'
    exact h'
  | cast j =>
    rw [transition,Fin.lastCases_castSucc]
    have h' := (D.inc_cost j.succ).scale k
    rw [add_zero] at h'
    exact h'

theorem intertwine (hk : k ≠ 0) (hi : p₀ * i = 1) (j : Fin (n+1)) :
    D.assemble (fun l => component X W L p₀ k l.val) *
      transition X W L p₀ i k D j = L * lift X.V (component X W L p₀ k j.val) := by
  induction j using Fin.lastCases with
  | last =>
    rw [transition,Fin.lastCases_last,Matrix.mul_smul,← Matrix.mul_assoc,D.assemble_inc]
    change (k^n)⁻¹ • ((show Matrix B W.V K from component X W L p₀ k 0) *
      (i * front X W L p₀ n)) = L * lift X.V (component X W L p₀ k n)
    rw [component_zero,← Matrix.mul_assoc,hi,Matrix.one_mul,component,lift_smul,Matrix.mul_smul]
    rfl
  | cast j =>
    rw [transition,Fin.lastCases_castSucc,Matrix.mul_smul,D.assemble_inc]
    exact component_step X W L p₀ k hk j.val

end Companion

open Companion

/-- Proposition 7.1, first paragraph. The quotient and the operator are
assembled over exactly the m = n + 1 summands Xʲ W. The map p₀ is the
paper's p. The quotient q has q₀ = p₀ and the operator A is the paper's M. -/
theorem companion (R : M.Ribbon hs) (X W : Tag b hb)
    {B : Type} [Fintype B] [DecidableEq B] (C : Action t (Local p) B)
    (L : Matrix B (X.V × B) (Local p)) (p₀ : Matrix B W.V (Local p))
    (i : Matrix W.V B (Local p)) (k : Local p) (hk : k ≠ 0) (n : ℕ)
    (hi : p₀ * i = 1) (hgood : ∀ j, State.good (seq X W j).act C (step X W L p₀ j))
    (h : Bound M (X.prod (seq X W n)) W (i * front X W L p₀ n) ((n+1) • ν p k)) :
    ∃ (P : Tag b hb) (q : Matrix B P.V (Local p)) (g : Matrix P.V B (Local p))
      (A : Matrix P.V (X.V × P.V) (Local p)),
      State.good P.act C q ∧ q * g = 1 ∧ q * A = L * lift X.V q ∧
      Bound M (X.prod P) P A (ν p k) := by
  let S := summands X W n
  let P := direct S
  let D := directSplit R S
  let E := liftSplit R X D
  let c : ∀ j, Matrix B (S j).V K := fun j => component X W L p₀ k j.val
  let q : Matrix B P.V K := D.assemble c
  let T : ∀ j, Matrix P.V (X.prod (S j)).V K := transition X W L p₀ i k D
  let A := E.assemble T
  have t_cost (j) : Bound M (X.prod (S j)) P (T j) (ν p k) :=
    transition_cost X W L p₀ i k D hk h j
  refine ⟨P,q,(show Matrix P.V W.V K from D.inc 0) * i,A,?_,?_,?_,?_⟩
  · exact D.assemble_good C c fun j => (arrows _ _).smul_mem _ (hgood j.val)
  · rw [← Matrix.mul_assoc]
    have e : q * (show Matrix P.V W.V K from D.inc 0) = p₀ :=
      (D.assemble_inc c 0).trans (component_zero X W L p₀ k)
    rw [e,hi]
  · apply E.ext_columns
    intro j
    rw [Matrix.mul_assoc,show A * E.inc j = T j from E.assemble_inc T j]
    change q * T j = L * lift X.V q * lift X.V (D.inc j)
    rw [Matrix.mul_assoc,← lift_mul,show q * D.inc j = c j from D.assemble_inc c j]
    exact intertwine X W L p₀ i k D hk hi j
  · apply bound_of_blocks E D A (E.assemble_good P.act T (fun j => (t_cost j).good))
    intro j
    rw [show A * E.inc j = T j from E.assemble_inc T j]
    exact t_cost j

end LeanK6.Divisibility
