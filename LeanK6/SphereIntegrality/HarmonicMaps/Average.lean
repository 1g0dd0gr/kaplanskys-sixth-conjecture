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

public import LeanK6.SphereIntegrality.HarmonicMaps.Crest
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Averages over the classes of a labelling

`avg f c` replaces each vector of the list `c` by the mean of the vectors with
the same label. If two equal vectors have different labels, then another
labelling has a larger value of `sq (avg f c) + spare f` (`gain`). -/
noncomputable section
namespace HarmonicMaps.Coincide
open Finset
open scoped RealInnerProductSpace

variable {η : Type} [Fintype η] [DecidableEq η] {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- The mean of the vectors with the same label. -/
def avg (f : η → η) : (η → V) →ₗ[ℝ] (η → V) where
  toFun c i := ((univ.filter fun j => f j = f i).card : ℝ)⁻¹•∑ j ∈ univ.filter fun j => f j = f i, c j
  map_add' c c' := by funext i; simp [sum_add_distrib]
  map_smul' s c := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; rw [← smul_sum,smul_comm]

theorem avg_apply (f : η → η) (c : η → V) (i : η) :
    avg f c i = ((univ.filter fun j => f j = f i).card : ℝ)⁻¹•∑ j ∈ univ.filter fun j => f j = f i, c j := rfl

/-- The sum of the squares. -/
def sq (c : η → V) : ℝ := ∑ i, ‖c i‖^2

theorem sq_nonneg' (c : η → V) : 0 ≤ sq c := sum_nonneg fun _ _ => by positivity
theorem sq_zero {c : η → V} (h : sq c = 0) : c = 0 := by
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h i (mem_univ i)
  simpa using this

theorem card_pos' (f : η → η) (i : η) : (0 : ℝ) < (univ.filter fun j => f j = f i).card :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i,by simp⟩)

theorem avg_fib {f : η → η} {i j : η} (h : f i = f j) (c : η → V) : avg f c i = avg f c j := by
  rw [avg_apply,avg_apply,h]

theorem avg_dot (f : η → η) (c : η → V) {e : η → V} (he : ∀ i j, f i = f j → e i = e j) :
    ∑ i, ⟪avg f c i,e i⟫ = ∑ i, ⟪c i,e i⟫ := by
  have h : ∀ i, ⟪avg f c i,e i⟫ = ∑ j, if f j = f i then ((univ.filter fun k => f k = f j).card : ℝ)⁻¹*⟪c j,e j⟫ else 0 := by
    intro i
    rw [avg_apply,real_inner_smul_left,sum_inner,mul_sum,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h,he j i h]
    · rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h' : ∀ i, (f j = f i) = (f i = f j) := fun i => propext eq_comm
  simp_rw [h']
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (card_pos' f j).ne',one_mul]

theorem avg_const {f : η → η} {e : η → V} (he : ∀ i j, f i = f j → e i = e j) : avg f e = e := by
  funext i
  rw [avg_apply,sum_congr rfl (g := fun _ => e i) fun j hj => he j i (mem_filter.mp hj).2,sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (card_pos' f i).ne',one_smul]

/-- The theorem of Pythagoras for the average. -/
theorem sq_split (f : η → η) (c : η → V) {b : η → V} (hb : ∀ i j, f i = f j → b i = b j) :
    sq (c-b) = sq (c-avg f c)+sq (avg f c-b) := by
  have z : ∑ i, ⟪c i-avg f c i,avg f c i-b i⟫ = 0 := by
    have := avg_dot f c (e := fun i => avg f c i-b i) fun i j h => by rw [avg_fib h,hb i j h]
    simp_rw [inner_sub_left,sum_sub_distrib,this,sub_self]
  have h : ∀ i, ‖(c-b) i‖^2 = ‖(c-avg f c) i‖^2+2*⟪c i-avg f c i,avg f c i-b i⟫+‖(avg f c-b) i‖^2 := fun i => by
    rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,← norm_add_sq_real,sub_add_sub_cancel]
  rw [sq,sum_congr rfl fun i _ => h i,sum_add_distrib,sum_add_distrib,← mul_sum,z,mul_zero,add_zero,sq,sq]

theorem sq_avg (f : η → η) (c : η → V) : sq (avg f c) = sq c-sq (c-avg f c) := by
  have := sq_split f c (b := 0) fun _ _ _ => rfl
  rw [sub_zero,sub_zero] at this
  linarith

theorem sq_least (f : η → η) (c : η → V) {b : η → V} (hb : ∀ i j, f i = f j → b i = b j) :
    sq c-sq (c-b) ≤ sq (avg f c) := by
  have := sq_split f c hb
  have := sq_avg f c
  have := sq_nonneg' (avg f c-b)
  linarith

theorem avg_unique {f : η → η} {x y : η → V} (hx : ∀ i j, f i = f j → x i = x j) (hy : ∀ i j, f i = f j → y i = y j)
    (h : ∀ e : η → V, (∀ i j, f i = f j → e i = e j) → ∑ i, ⟪x i,e i⟫ = ∑ i, ⟪y i,e i⟫) : x = y := by
  have k := h (x-y) fun i j e => by rw [Pi.sub_apply,Pi.sub_apply,hx i j e,hy i j e]
  refine sub_eq_zero.mp (sq_zero ?_)
  rw [← sub_eq_zero,← sum_sub_distrib] at k
  rw [sq,← k]
  refine sum_congr rfl fun i _ => ?_
  rw [← inner_sub_left,← real_inner_self_eq_norm_sq]; rfl

theorem avg_comp {f g : η → η} (h : ∀ i j, g i = g j → f i = f j) (c : η → V) : avg f (avg g c) = avg f c :=
  avg_unique (fun _ _ e => avg_fib e _) (fun _ _ e => avg_fib e _) fun e he => by
    rw [avg_dot f _ he,avg_dot f _ he,avg_dot g _ fun i j k => he i j (h i j k)]

theorem avg_same {f g : η → η} (h : ∀ i j, g i = g j ↔ f i = f j) (c : η → V) : avg f c = avg g c := by
  rw [← avg_comp (f := f) (g := g) (fun i j => (h i j).mp) c]
  exact avg_const fun i j e => avg_fib ((h i j).mpr e) c

theorem avg_map (f : η → η) (U : V →ₗ[ℝ] V') (c : η → V) : avg f (fun i => U (c i)) = fun i => U (avg f c i) := by
  funext i; rw [avg_apply,avg_apply,map_smul,map_sum]

/-- The number of labels which are not used. -/
def spare (f : η → η) : ℝ := (Fintype.card η : ℝ)-(univ.image f).card

theorem spare_nonneg (f : η → η) : 0 ≤ spare f := by
  rw [spare,sub_nonneg]; exact_mod_cast card_image_le.trans_eq card_univ
theorem spare_le (f : η → η) : spare f ≤ Fintype.card η := by
  rw [spare]; linarith [(Nat.cast_nonneg (univ.image f).card : (0:ℝ) ≤ _)]

theorem fib_sum (f : η → η) (c : η → V) (j : η) (w : V) : ∑ k, (if f k = f j then ⟪c k-avg f c k,w⟫ else 0) = 0 := by
  have := avg_dot f c (e := fun k => if f k = f j then w else 0) fun i j h => by rw [h]
  have t : ∑ i, (⟪c i,if f i = f j then w else 0⟫-⟪avg f c i,if f i = f j then w else 0⟫) = 0 := by
    rw [sum_sub_distrib,this,sub_self]
  refine Eq.trans ?_ t
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [inner_sub_left]
  · rw [inner_zero_right,inner_zero_right,sub_zero]

theorem fib_card (f : η → η) (j : η) {s : ℝ} (hs : 0 ≤ s) :
    ∑ k, (if f k = f j then s else 0) ≤ Fintype.card η*s := by
  refine (sum_le_sum (g := fun _ => s) fun k _ => ?_).trans (by simp)
  split_ifs <;> linarith

/-- Moving one vector to a nearer class. -/
theorem move {f : η → η} {c : η → V} {i j : η} (e : c i = c j) (h : f i ≠ f j)
    (d : ‖c j-avg f c i‖ ≤ ‖c j-avg f c j‖) :
    ∃ g : η → η, sq (avg f c)+spare f+(Fintype.card η : ℝ)⁻¹*‖c j-avg f c j‖^2 ≤ sq (avg g c)+spare g := by
  set m := avg f c with hm
  set N : ℝ := (Fintype.card η : ℝ) with hN
  have N0 : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  let g : η → η := fun k => if k = j then f i else f k
  let b : η → V := fun k => if k = j then m i else if f k = f j then m j+N⁻¹•(m j-c j) else m k
  have hb : ∀ k l, g k = g l → b k = b l := by
    intro k l
    have mm : ∀ k l, f k = f l → m k = m l := fun k l h => avg_fib h c
    simp only [g,b]
    by_cases hk : k = j <;> by_cases hl : l = j <;> simp only [hk,hl,ite_true,ite_false] <;> intro r
    · trivial
    · rw [ite_eq_right (fun q => h (r.trans q)),mm _ _ r]
    · rw [r,ite_eq_right h,mm _ _ r]
    · rw [r,mm _ _ r]
  have sp : spare f ≤ spare g := by
    have : univ.image g ⊆ univ.image f := fun x hx => by
      obtain ⟨k,-,rfl⟩ := mem_image.mp hx
      simp only [g]; split_ifs <;> exact mem_image_of_mem _ (mem_univ _)
    have : ((univ.image g).card : ℝ) ≤ (univ.image f).card := by exact_mod_cast card_le_card this
    simp only [spare]; linarith
  have key : ∀ k, ‖(c-b) k‖^2 = ‖(c-m) k‖^2+(-(2*N⁻¹)*(if f k = f j then ⟪c k-m k,m j-c j⟫ else 0)
      +(if f k = f j then N⁻¹^2*‖c j-m j‖^2 else 0))
      +(if k = j then ‖c j-m i‖^2-‖c j-m j‖^2-2*N⁻¹*‖c j-m j‖^2-N⁻¹^2*‖c j-m j‖^2 else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk
      have : ⟪c k-m k,m k-c k⟫ = -‖c k-m k‖^2 := by
        rw [← neg_sub (c k) (m k),inner_neg_right,real_inner_self_eq_norm_sq]
      simp only [Pi.sub_apply,b,ite_true,this]; ring
    · by_cases hf : f k = f j
      · have a : c k-(m j+N⁻¹•(m j-c j)) = (c k-m k)-N⁻¹•(m j-c j) := by
          rw [hm,avg_fib hf c]; abel
        simp only [Pi.sub_apply,b,hk,hf,ite_true,ite_false,a]
        rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_rev (m j)]
        ring
      · simp only [Pi.sub_apply,b,hk,hf,ite_false]; ring
  have total : sq (c-b) ≤ sq (c-m)-N⁻¹*‖c j-m j‖^2 := by
    rw [sq,sum_congr rfl fun k _ => key k,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_ite_eq' univ j,ite_eq_left (mem_univ j)]
    have z := fib_sum f c j (m j-c j)
    rw [← hm] at z
    rw [z]
    have s := fib_card f j (s := N⁻¹^2*‖c j-m j‖^2) (by positivity)
    have t : N*(N⁻¹^2*‖c j-m j‖^2) = N⁻¹*‖c j-m j‖^2 := by field_simp
    rw [← hN,t] at s
    have u : ‖c j-m i‖^2 ≤ ‖c j-m j‖^2 := pow_le_pow_left₀ (norm_nonneg _) d 2
    have v : 0 ≤ N⁻¹^2*‖c j-m j‖^2 := by positivity
    simp only [sq]
    linarith
  refine ⟨g,?_⟩
  have h₁ := sq_least g c hb
  have h₂ := sq_avg f c
  rw [← hm] at h₂
  linarith

/-- Joining two classes. -/
theorem join {f : η → η} {c : η → V} {i j : η} (h : f i ≠ f j) :
    ∃ g : η → η, sq (avg f c)+spare f+1-Fintype.card η*‖avg f c j-avg f c i‖^2 ≤ sq (avg g c)+spare g := by
  set m := avg f c with hm
  let g : η → η := fun k => if f k = f j then f i else f k
  let b : η → V := fun k => if f k = f j then m i else m k
  have hb : ∀ k l, g k = g l → b k = b l := by
    intro k l
    have mm : ∀ k l, f k = f l → m k = m l := fun k l h => avg_fib h c
    simp only [g,b]
    by_cases hk : f k = f j <;> by_cases hl : f l = f j <;> simp only [hk,hl,ite_true,ite_false] <;> intro r
    · trivial
    · exact mm _ _ r
    · exact mm _ _ r
    · exact mm _ _ r
  have sp : spare f+1 ≤ spare g := by
    have : univ.image g ⊆ (univ.image f).erase (f j) := fun x hx => by
      obtain ⟨k,-,rfl⟩ := mem_image.mp hx
      simp only [g]; split_ifs with q
      · exact mem_erase.mpr ⟨h,mem_image_of_mem _ (mem_univ _)⟩
      · exact mem_erase.mpr ⟨q,mem_image_of_mem _ (mem_univ _)⟩
    have := (card_le_card this).trans_lt (card_erase_lt_of_mem (mem_image_of_mem f (mem_univ j)))
    have : ((univ.image g).card : ℝ)+1 ≤ (univ.image f).card := by exact_mod_cast this
    simp only [spare]; linarith
  have key : ∀ k, ‖(c-b) k‖^2 = ‖(c-m) k‖^2+(2*(if f k = f j then ⟪c k-m k,m j-m i⟫ else 0)
      +(if f k = f j then ‖m j-m i‖^2 else 0)) := by
    intro k
    by_cases hf : f k = f j
    · have a : c k-m i = (c k-m k)+(m j-m i) := by rw [hm,avg_fib hf c]; abel
      simp only [Pi.sub_apply,b,hf,ite_true,a]
      rw [norm_add_sq_real]; ring
    · simp only [Pi.sub_apply,b,hf,ite_false]; ring
  have total : sq (c-b) ≤ sq (c-m)+Fintype.card η*‖m j-m i‖^2 := by
    rw [sq,sum_congr rfl fun k _ => key k,sum_add_distrib,sum_add_distrib,← mul_sum]
    have z := fib_sum f c j (m j-m i)
    rw [← hm] at z
    rw [z]
    have s := fib_card f j (s := ‖m j-m i‖^2) (by positivity)
    simp only [sq]
    linarith
  refine ⟨g,?_⟩
  have h₁ := sq_least g c hb
  have h₂ := sq_avg f c
  rw [← hm] at h₂
  linarith

/-- A labelling which separates equal vectors is far from the best one. -/
theorem gain {f : η → η} {c : η → V} {i j : η} (e : c i = c j) (h : f i ≠ f j) :
    ∃ g : η → η, sq (avg f c)+spare f+(4*(Fintype.card η : ℝ)^2+1)⁻¹ ≤ sq (avg g c)+spare g := by
  wlog d : ‖c j-avg f c i‖ ≤ ‖c j-avg f c j‖ generalizing i j
  · exact this e.symm h.symm (by rw [e]; exact (not_le.mp d).le)
  set N : ℝ := (Fintype.card η : ℝ) with hN
  have N0 : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  set D := ‖c j-avg f c j‖ with hD
  have γ : (4*N^2+1)⁻¹*(4*N^2+1) = 1 := inv_mul_cancel₀ (by positivity)
  set γ' := (4*N^2+1)⁻¹ with hγ
  by_cases s : N*γ' ≤ D^2
  · obtain ⟨g,hg⟩ := move e h d
    refine ⟨g,le_trans ?_ hg⟩
    have : γ' ≤ N⁻¹*D^2 := by
      rw [inv_mul_eq_div,le_div_iff₀ N0]; linarith
    linarith
  · obtain ⟨g,hg⟩ := join (c := c) h
    refine ⟨g,le_trans ?_ hg⟩
    have t : ‖avg f c j-avg f c i‖ ≤ 2*D := by
      have := norm_sub_le (c j-avg f c i) (c j-avg f c j)
      rw [sub_sub_sub_cancel_left] at this
      linarith
    have t' : ‖avg f c j-avg f c i‖^2 ≤ (2*D)^2 := pow_le_pow_left₀ (norm_nonneg _) t 2
    have := mul_le_mul_of_nonneg_left t' N0.le
    have := mul_le_mul_of_nonneg_left (not_le.mp s).le N0.le
    rw [← hN]
    nlinarith

end HarmonicMaps.Coincide
