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

public import LeanK6.Divisibility.TensorPowers.PowerSlope
public import LeanK6.TensorNorms.Filtrations.PairingGap
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-!
# The stabilized norm from multilinear words (§6.1)

Finite-stage norms, uniform ordered two-block estimates, and a one-sided
reordering bound independent of length give a limit on nonzero arrows.
It is finite, homogeneous under scalar multiplication, and ultrametric.
For the last property, an equivalence sorts the positions of each mixed
word in the multilinear expansion over subsets. The argument applies to
noncommuting words.
-/

noncomputable section
namespace LeanK6.Power
open LeanK6.Orthogonal
open Filter Topology

universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {w : AddValuation K (WithTop ℝ)} {C D : ℝ}

/-- A family of multilinear word maps with a separate norm in each degree. The ambient
spaces may vary arbitrarily with the degree. -/
structure Words (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] where
  W : ℕ → Type v
  [group : ∀ n, AddCommGroup (W n)]
  [module : ∀ n, Module K (W n)]
  b : ∀ n, W n → WithTop ℝ
  word : ∀ n, MultilinearMap (RingHom.id K) (fun _ : Fin n => V) (W n)

attribute [instance] Words.group Words.module

variable (P : Words K V)

def Words.cost {n : ℕ} (a : Fin n → V) := P.b n (P.word n a)
def Words.pure (x : V) (n : ℕ) := P.cost (fun _ : Fin n => x)
def Words.seq (x : V) (n : ℕ) : ℝ := (P.pure x n).untopD 0

/-- Coarse word estimates require additivity on ordered products of two constant blocks
and a one-sided uniform bound for permutations. -/
structure Coarse (P : Words K V) (w : AddValuation K (WithTop ℝ)) (C D : ℝ) : Prop where
  norm : ∀ n, IsNorm w (P.b n)
  lower : ∀ (x y : V) (m n : ℕ), P.pure x m + P.pure y n ≤ (C : WithTop ℝ) +
    P.cost (Fin.append (fun _ : Fin m => x) (fun _ : Fin n => y))
  upper : ∀ (x y : V) (m n : ℕ),
    P.cost (Fin.append (fun _ : Fin m => x) (fun _ : Fin n => y)) ≤
      (C : WithTop ℝ) + (P.pure x m + P.pure y n)
  paired : ∀ x, x ≠ 0 → (∀ n, P.pure x n ≠ ⊤) ∧ PairedPowers (P.seq x) C
  permute : ∀ n (a : Fin n → V) (π : Equiv.Perm (Fin n)),
    P.cost (a ∘ π) ≤ (D : WithTop ℝ) + P.cost a

def Words.rate (C : ℝ) (x : V) := slope (P.seq x) C

/-- The zero arrow is treated separately. Its empty power is not zero. -/
def Words.stable (C : ℝ) (x : V) : WithTop ℝ := by
  classical
  exact if x = 0 then ⊤ else (P.rate C x : WithTop ℝ)

theorem Words.stable_zero (C : ℝ) : P.stable C 0 = ⊤ := by simp [Words.stable]

theorem Words.stable_ne_zero {x : V} (hx : x ≠ 0) (C : ℝ) :
    P.stable C x = (P.rate C x : WithTop ℝ) := by simp [Words.stable,hx]

theorem Words.stable_top (C : ℝ) (x : V) : P.stable C x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0
  · simp only [hx,P.stable_zero]
  rw [P.stable_ne_zero hx]
  simp [hx]

theorem append_const {V : Type*} (x : V) (m n : ℕ) :
    Fin.append (fun _ : Fin m => x) (fun _ : Fin n => x) = fun _ => x := by
  funext i
  cases i using Fin.addCases with
  | left i => exact Fin.append_left _ _ i
  | right j => exact Fin.append_right _ _ j

/-- Explicitly group the positions of a binary word into two blocks.
No assumption that the two letters are distinct is necessary. -/
theorem sort_word {V : Type*} {l : ℕ} (S : Finset (Fin l)) (x y : V) :
    ∃ m n : ℕ, ∃ e : Fin (m+n) ≃ Fin l,
      (S.piecewise (fun _ => x) (fun _ => y)) ∘ e =
      Fin.append (fun _ : Fin m => x) (fun _ : Fin n => y) := by
  let I := {i : Fin l // i ∈ S}
  let J := {i : Fin l // i ∉ S}
  let a := (Fintype.equivFin I).symm
  let b := (Fintype.equivFin J).symm
  let e : Fin (Fintype.card I + Fintype.card J) ≃ Fin l :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨_,_,e,?_⟩
  funext i
  cases i using Fin.addCases with
  | left i =>
    have he : e (Fin.castAdd (Fintype.card J) i) = (a i).val := by
      unfold e
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd (n := Fintype.card J) i]
      rfl
    rw [Function.comp_apply,he,Fin.append_left]
    exact Finset.piecewise_eq_of_mem _ _ _ (a i).property
  | right i =>
    have he : e (Fin.natAdd (Fintype.card I) i) = (b i).val := by
      unfold e
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd (m := Fintype.card I) i]
      rfl
    rw [Function.comp_apply,he,Fin.append_right]
    exact Finset.piecewise_eq_of_notMem _ _ _ (b i).property

variable {P} {x y : V}

/-- The finite trace bound guarantees that both pure tensors are
nonzero in every degree, including degree zero. Its right side is
exactly the valuation of the indicated power of the trace. -/
theorem paired_of_trace {W : Type*} [AddCommGroup W] [Module K W]
    (P : Words K V) (Q : Words K W) (x : V) (y : W) (w : AddValuation K (WithTop ℝ))
    (C : ℝ) (hC : 0 ≤ C) (t : K) (ht : t ≠ 0)
    (htrace : ∀ n : ℕ, P.pure x n + Q.pure y n ≤ w (t^n))
    (hlower : ∀ m n : ℕ, Q.pure y m + Q.pure y n ≤ (C : WithTop ℝ) + Q.pure y (m+n)) :
    (∀ n, P.pure x n ≠ ⊤) ∧ PairedPowers (P.seq x) C := by
  have ok (n : ℕ) := WithTop.add_ne_top.mp
    (ne_top_of_le_ne_top (w.ne_top_iff.mpr (pow_ne_zero n ht)) (htrace n))
  have h₁ (n : ℕ) : P.pure x n = (P.seq x n : WithTop ℝ) := by
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ok n).1
    rw [Words.seq,← hr,WithTop.untopD_coe]
  have h₂ (n : ℕ) : Q.pure y n = (Q.seq y n : WithTop ℝ) := by
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ok n).2
    rw [Words.seq,← hr,WithTop.untopD_coe]
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr ht)
  refine ⟨fun n => (ok n).1, Q.seq y, r, ?_, ?_⟩
  · intro m n
    simpa only [h₂,← WithTop.coe_add,WithTop.coe_le_coe] using hlower m n
  · intro n
    have hu := htrace n
    rw [w.map_pow,← hr,← WithTop.coe_nsmul,nsmul_eq_mul,h₁,h₂,← WithTop.coe_add,
      WithTop.coe_le_coe] at hu
    exact hu.trans (le_add_of_nonneg_right hC)

theorem Coarse.pure_ne (H : Coarse P w C D) (hx : x ≠ 0) (n : ℕ) :
    P.pure x n ≠ ⊤ := (H.paired x hx).1 n

theorem Coarse.first (H : Coarse P w C D) (x : V) (hx : x ≠ 0) :
    P.pure x 1 ≠ ⊤ := H.pure_ne hx 1

theorem Coarse.pure_eq (H : Coarse P w C D) (hx : x ≠ 0) (n : ℕ) :
    P.pure x n = (P.seq x n : WithTop ℝ) := by
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (H.pure_ne hx n)
  rw [Words.seq,← ht,WithTop.untopD_coe]

theorem Coarse.defect (H : Coarse P w C D) (hx : x ≠ 0) : Defect (P.seq x) C := by
  intro m n
  have hl := H.lower x x m n
  have hu := H.upper x x m n
  have h₁ : P.cost (Fin.append (fun _ : Fin m => x) (fun _ : Fin n => x)) =
      P.pure x (m+n) := by rw [append_const]; rfl
  simp only [h₁,H.pure_eq hx,← WithTop.coe_add,WithTop.coe_le_coe] at hl hu
  rw [abs_le]
  constructor <;> linarith

theorem Coarse.lower_powers (H : Coarse P w C D) (hx : x ≠ 0) :
    LowerPowers (P.seq x) C := by
  intro m n
  have hl := H.lower x x m n
  have h₁ : P.cost (Fin.append (fun _ : Fin m => x) (fun _ : Fin n => x)) =
      P.pure x (m+n) := by rw [append_const]; rfl
  simpa only [h₁,H.pure_eq hx,← WithTop.coe_add,WithTop.coe_le_coe] using hl

theorem Coarse.limit (H : Coarse P w C D) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => P.seq x n / n) atTop (𝓝 (P.rate C x)) :=
  (H.lower_powers hx).converges (H.paired x hx).2

theorem Coarse.tracks (H : Coarse P w C D) (hx : x ≠ 0) :
    Tracks (P.seq x) (P.rate C x) C := (H.defect hx).tracks (H.limit hx)

theorem Coarse.reindex (H : Coarse P w C D) {m n : ℕ}
    (a : Fin n → V) (e : Fin m ≃ Fin n) :
    P.cost (a ∘ e) ≤ (D : WithTop ℝ) + P.cost a := by
  have h : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  exact H.permute n a e

/-- The rate of a nonzero vector scales by the valuation of a nonzero
scalar. -/
theorem Coarse.rate_smul (H : Coarse P w C D) {a : K} (ha : a ≠ 0) (hx : x ≠ 0)
    {d : ℝ} (hd : w a = (d : WithTop ℝ)) :
    P.rate C (a • x) = d + P.rate C x := by
  have hax := smul_ne_zero ha hx
  have hseq : P.seq (a • x) = fun n : ℕ => (n:ℝ)*d + P.seq x n := by
    funext n
    have hp : P.pure (a • x) n = w (a^n) + P.pure x n := by
      have he := (P.word n).map_smul_univ (fun _ => a) (fun _ => x)
      rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin,RingHom.id_apply] at he
      simp only [Words.pure,Words.cost,he,(H.norm n).smul]
    rw [H.pure_eq hax,w.map_pow,hd,← WithTop.coe_nsmul,nsmul_eq_mul,H.pure_eq hx,
      ← WithTop.coe_add,WithTop.coe_eq_coe] at hp
    exact hp
  apply (H.tracks hax).unique (D := C)
  rw [hseq]
  exact (H.tracks hx).shift d

/-- The lower bound on mixed terms is uniform in the permutation and the word length. -/
theorem Coarse.mixed (H : Coarse P w C D) (hx : x ≠ 0) (hy : y ≠ 0) {l : ℕ}
    (S : Finset (Fin l)) :
    (((l:ℝ) * min (P.rate C x) (P.rate C y) : ℝ) : WithTop ℝ) ≤
      ((C+C+C+D : ℝ) : WithTop ℝ) +
        P.cost (S.piecewise (fun _ => x) (fun _ => y)) := by
  obtain ⟨m,n,e,he⟩ := sort_word S x y
  have hn : m+n=l := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hs := H.reindex (S.piecewise (fun _ => x) (fun _ => y)) e
  rw [he] at hs
  have hl := (H.tracks hx).min_block (H.tracks hy) m n
  rw [hn,add_comm (P.seq x m + P.seq y n)] at hl
  have hi := WithTop.coe_le_coe (α := ℝ) |>.mpr hl
  rw [WithTop.coe_add,WithTop.coe_add (P.seq x m),← H.pure_eq hx,← H.pure_eq hy] at hi
  apply hi.trans
  have hb := (H.lower x y m n).trans (add_le_add_right hs _)
  simpa only [WithTop.coe_add,add_assoc] using add_le_add_right hb ((C+C : ℝ) : WithTop ℝ)

/-- In the multilinear expansion each subset of positions contributes one summand, in the
order of the word. -/
theorem Coarse.expand (H : Coarse P w C D) (hx : x ≠ 0) (hy : y ≠ 0) (n : ℕ) :
    (((n:ℝ) * min (P.rate C x) (P.rate C y) : ℝ) : WithTop ℝ) ≤
      ((C+C+C+D : ℝ) : WithTop ℝ) + P.pure (x+y) n := by
  let c : WithTop ℝ := ((C+C+C+D : ℝ) : WithTop ℝ)
  let t : WithTop ℝ := (((n:ℝ) * min (P.rate C x) (P.rate C y) : ℝ) : WithTop ℝ)
  let f (S : Finset (Fin n)) := P.word n (S.piecewise (fun _ => x) (fun _ => y))
  have hsum : t ≤ c + P.b n (∑ S, f S) :=
    (H.norm n).sum_shift (fun S _ => H.mixed hx hy S)
  have he := (P.word n).map_add_univ (fun _ => x) (fun _ => y)
  change P.word n (fun _ => x+y) = ∑ S, f S at he
  rw [← he] at hsum
  exact hsum

theorem Coarse.stable_norm (H : Coarse P w C D) : IsNorm w (P.stable C) where
  top := P.stable_top C
  smul a x := by
    by_cases ha : a = 0
    · rw [ha,zero_smul,P.stable_zero,w.map_zero,WithTop.top_add]
    by_cases hx : x = 0
    · rw [hx,smul_zero,P.stable_zero,WithTop.add_top]
    obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr ha)
    rw [P.stable_ne_zero (smul_ne_zero ha hx),P.stable_ne_zero hx,
      H.rate_smul ha hx hd.symm,WithTop.coe_add,hd]
  add x y := by
    by_cases hx : x = 0
    · rw [hx,zero_add]; exact min_le_right _ _
    by_cases hy : y = 0
    · rw [hy,add_zero]; exact min_le_left _ _
    by_cases hz : x+y = 0
    · rw [hz,P.stable_zero]; exact le_top
    rw [P.stable_ne_zero hx,P.stable_ne_zero hy,P.stable_ne_zero hz,
      ← WithTop.coe_min,WithTop.coe_le_coe]
    apply (H.tracks hz).lower (C := C+C+C+D)
    intro n
    have hn := H.expand hx hy n
    rw [H.pure_eq hz,← WithTop.coe_add,WithTop.coe_le_coe,add_comm (C+C+C+D)] at hn
    exact hn

theorem Coarse.zero_power (H : Coarse P w C D) (n : ℕ) (hn : 0 < n) :
    P.pure 0 n = ⊤ := by
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  change P.b n (P.word n 0) = ⊤
  rw [MultilinearMap.map_zero,(H.norm n).zero]

theorem Coarse.pure_one (H : Coarse P w C D) (x : V) :
    P.pure x 1 ≤ (C : WithTop ℝ) + P.stable C x ∧
    P.stable C x ≤ (C : WithTop ℝ) + P.pure x 1 := by
  by_cases hx : x = 0
  · rw [hx,H.zero_power 1 Nat.zero_lt_one,P.stable_zero,WithTop.add_top]
    exact ⟨le_rfl,le_rfl⟩
  have h := abs_le.mp (H.tracks hx).one
  rw [H.pure_eq hx,P.stable_ne_zero hx,← WithTop.coe_add,← WithTop.coe_add,
    WithTop.coe_le_coe,WithTop.coe_le_coe]
  constructor <;> linarith

/-- The resulting gauge is independent of the choice of defect bound. -/
theorem Coarse.independent {C' D' : ℝ} (H : Coarse P w C D) (H' : Coarse P w C' D') :
    P.stable C = P.stable C' := by
  ext x
  by_cases hx : x = 0
  · rw [hx,P.stable_zero,P.stable_zero]
  rw [P.stable_ne_zero hx,P.stable_ne_zero hx]
  exact congrArg _ ((H.tracks hx).unique (H'.tracks hx))

end LeanK6.Power
