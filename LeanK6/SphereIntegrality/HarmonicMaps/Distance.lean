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

public import LeanK6.SphereIntegrality.HarmonicMaps.Minors
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The distance of two split norms

`fam b u y` is the weighted size of the wedge of a family `y`. It depends only on the
norm. The Euclidean length of the differences of the weights in a common basis is a
distance (`triangle`).
-/
noncomputable section
namespace HarmonicMaps
open Module Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}

section Majorize

/-- If the sums of `a` over the subsets are bounded by `S` of the cardinality,
with equality for the whole set, then the same holds for sums with sorted
weights. -/
theorem abel {n : ℕ} (a x : Fin n → ℝ) (S : ℕ → ℝ) (S0 : S 0 = 0) (h : ∀ J : Finset (Fin n), ∑ i ∈ J, a i ≤ S J.card)
    (eq : ∑ i, a i = S n) (anti : Antitone x) : ∑ i, x i*a i ≤ ∑ i : Fin n, x i*(S (i+1)-S i) := by
  rcases n with _ | n
  · simp
  let f (k : ℕ) : ℝ := if h : k < n+1 then a ⟨k, h⟩ else 0
  let g (k : ℕ) : ℝ := if h : k < n+1 then x ⟨k, h⟩ else 0
  have ff (i : Fin (n+1)) : f i = a i := dite_eq_left i.isLt
  have gg (i : Fin (n+1)) : g i = x i := dite_eq_left i.isLt
  have part (k : ℕ) (hk : k ≤ n+1) : ∑ i ∈ range k, f i ≤ S k := by
    have := h (univ.filter fun i : Fin (n+1) => (i : ℕ) < k)
    have c : (univ.filter fun i : Fin (n+1) => (i : ℕ) < k).card = k := by
      rw [Fin.card_filter_val_lt, min_eq_right hk]
    rw [c] at this
    refine le_trans (le_of_eq ?_) this
    refine (sum_nbij (fun i : Fin (n+1) => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
      (fun k' hk' => ?_) fun i _ => (ff i).symm).symm
    · exact mem_range.mpr (mem_filter.mp hi).2
    · have := mem_range.mp (mem_coe.mp hk')
      exact ⟨⟨k', by omega⟩, by simpa using this, rfl⟩
  have tele (k : ℕ) : ∑ i ∈ range k, (S (i+1)-S i) = S k := by
    rw [sum_range_sub, S0, sub_zero]
  have e₁ : ∑ i, x i*a i = ∑ k ∈ range (n+1), g k • f k := by
    rw [Finset.sum_range]
    exact sum_congr rfl fun i _ => by rw [ff, gg, smul_eq_mul]
  have e₂ : ∑ i : Fin (n+1), x i*(S (i+1)-S i) = ∑ k ∈ range (n+1), g k • (S (k+1)-S k) := by
    rw [Finset.sum_range]
    exact sum_congr rfl fun i _ => by rw [gg, smul_eq_mul]
  have tot : ∑ i ∈ range (n+1), f i = S (n+1) := by
    rw [Finset.sum_range, ← eq]
    exact sum_congr rfl fun i _ => ff i
  rw [e₁, e₂, sum_range_by_parts g f, sum_range_by_parts g fun k => S (k+1)-S k, Nat.add_sub_cancel, tot, tele]
  refine sub_le_sub_left (sum_le_sum fun k hk => ?_) _
  have hk := mem_range.mp hk
  rw [tele, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonpos_left (part _ (by omega)) (sub_nonpos.mpr ?_)
  simp only [g]
  rw [dite_eq_left (by omega : k+1 < n+1), dite_eq_left (by omega : k < n+1)]
  exact anti (by simp [Fin.le_def])

/-- The sum of the largest entries. -/
def top (b : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i : Fin n, if (i : ℕ) < j then b (Tuple.sort (fun i => -b i) i) else 0

theorem top_sorted (b : Fin n → ℝ) : Antitone fun i => b (Tuple.sort (fun i => -b i) i) := fun i j h => by
  have := Tuple.monotone_sort (fun i => -b i) h
  simpa using this

theorem top_step (b : Fin n → ℝ) (i : Fin n) : top b (i+1)-top b i = b (Tuple.sort (fun i => -b i) i) := by
  rw [top, top, ← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
    by_cases h : (k : ℕ) < i
    · simp [h, h.trans (Nat.lt_succ_self _)]
    · rw [ite_eq_right h, ite_eq_right (by omega), sub_zero]
  · simp

theorem top_ge (b : Fin n → ℝ) (J : Finset (Fin n)) : ∑ i ∈ J, b i ≤ top b J.card := by
  let σ := Tuple.sort fun i => -b i
  let s : Fin n → ℝ := fun i => b (σ i)
  let x : Fin n → ℝ := fun i => if (i : ℕ) < J.card then 1 else 0
  have mono : Monovary x s := fun i j lt => by
    simp only [x]
    have : j < i := by
      by_contra h
      exact absurd (top_sorted b (not_lt.mp h)) (not_le.mpr lt)
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact zero_le_one | exact absurd ((Fin.lt_def.mp this).trans h₁) h₂
  -- the indicator of `J` is a permutation of `x`
  let y : Fin n → ℝ := fun i => if σ i ∈ J then 1 else 0
  have cardx : Fintype.card {i : Fin n // (i : ℕ) < J.card} = Fintype.card {i : Fin n // σ i ∈ J} := by
    have hJ : J.card ≤ n := by simpa using card_le_univ J
    rw [Fintype.card_subtype, Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hJ]
    exact card_equiv σ.symm (by simp)
  let e : Equiv.Perm (Fin n) := (Fintype.equivOfCardEq cardx).extendSubtype
  have he (i) : x i = y (e i) := by
    simp only [x, y]
    by_cases h : (i : ℕ) < J.card
    · rw [ite_eq_left h, ite_eq_left ((Fintype.equivOfCardEq cardx).extendSubtype_mem i h)]
    · rw [ite_eq_right h, ite_eq_right ((Fintype.equivOfCardEq cardx).extendSubtype_not_mem i h)]
  have key := mono.sum_comp_perm_mul_le_sum_mul (σ := e.symm)
  have l : ∑ i, x (e.symm i)*s i = ∑ i ∈ J, b i := by
    simp only [he, Equiv.apply_symm_apply, y, ite_mul, one_mul, zero_mul, s]
    rw [Equiv.sum_comp σ (fun i => if i ∈ J then b i else 0), sum_ite_mem, univ_inter]
  rw [l] at key
  refine key.trans (le_of_eq ?_)
  simp only [x, ite_mul, one_mul, zero_mul, s, top, σ]

/-- The Euclidean length is subadditive for majorized vectors. -/
theorem length_le (a b c : Fin n → ℝ) (h : ∀ J : Finset (Fin n), ∃ J₁ J₂ : Finset (Fin n), J₁.card = J.card ∧
    J₂.card = J.card ∧ ∑ i ∈ J, a i ≤ ∑ i ∈ J₁, b i+∑ i ∈ J₂, c i) (eq : ∑ i, a i = ∑ i, b i+∑ i, c i) :
    Real.sqrt (∑ i, a i^2) ≤ Real.sqrt (∑ i, b i^2)+Real.sqrt (∑ i, c i^2) := by
  let α := Tuple.sort fun i => -a i
  let β := Tuple.sort fun i => -b i
  let γ := Tuple.sort fun i => -c i
  have full (b : Fin n → ℝ) : top b n = ∑ i, b i := by
    simp only [top, Fin.is_lt, ite_true]
    exact Equiv.sum_comp _ b
  have key := abel (fun i => a (α i)) (fun i => a (α i)) (fun j => top b j+top c j) (by simp [top])
    (fun J => by
      obtain ⟨J₁, J₂, h₁, h₂, le⟩ := h (J.map α.toEmbedding)
      rw [card_map] at h₁ h₂
      rw [sum_map] at le
      refine le.trans (add_le_add ?_ ?_)
      · rw [← h₁]; exact top_ge b J₁
      · rw [← h₂]; exact top_ge c J₂)
    (by rw [full, full, ← eq]; exact Equiv.sum_comp α a) (top_sorted a)
  have e₁ : ∑ i, a (α i)*a (α i) = ∑ i, a i^2 := by
    simp only [← sq]
    exact Equiv.sum_comp α fun i => a i^2
  have e₂ : ∑ i : Fin n, a (α i)*(top b (i+1)+top c (i+1)-(top b i+top c i)) =
      ∑ i, a (α i)*b (β i)+∑ i, a (α i)*c (γ i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add, add_sub_add_comm, top_step, top_step]
  rw [e₁, e₂] at key
  have cs (b : Fin n → ℝ) (β : Equiv.Perm (Fin n)) :
      ∑ i, a (α i)*b (β i) ≤ Real.sqrt (∑ i, a i^2)*Real.sqrt (∑ i, b i^2) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => a (α i)) (fun i => b (β i))
    rwa [Equiv.sum_comp α fun i => a i^2, Equiv.sum_comp β fun i => b i^2] at this
  set A := Real.sqrt (∑ i, a i^2)
  have A2 : A^2 = ∑ i, a i^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  rw [← A2] at key
  have k := key.trans (add_le_add (cs b β) (cs c γ))
  rcases A0.eq_or_lt with z | p
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_left (by nlinarith) p
end Majorize

section Family

/-- The weighted size of the wedge of a family. -/
def fam {j : ℕ} (b : Basis (Fin n) K W) (u : Fin n → ℝ) (y : Fin j → W) : ℝ :=
  ⨆ f : Fin j → Fin n, ‖(slice b y f).det‖*Real.exp (∑ a, u (f a))

theorem fam_nonneg {j : ℕ} (b : Basis (Fin n) K W) (u : Fin n → ℝ) (y : Fin j → W) : 0 ≤ fam b u y :=
  Real.iSup_nonneg fun _ => by positivity

theorem fam_ge {j : ℕ} (b : Basis (Fin n) K W) (u : Fin n → ℝ) (y : Fin j → W) (f : Fin j → Fin n) :
    ‖(slice b y f).det‖*Real.exp (∑ a, u (f a)) ≤ fam b u y :=
  le_ciSup (f := fun f : Fin j → Fin n => ‖(slice b y f).det‖*Real.exp (∑ a, u (f a)))
    (Set.finite_range _).bddAbove f

theorem fam_mono {j : ℕ} {b e : Basis (Fin n) K W} {u w : Fin n → ℝ} (h' : ∀ v, wnorm b u v ≤ wnorm e w v)
    (y : Fin j → W) : fam b u y ≤ fam e w y := by
  refine Real.iSup_le (fun f => ?_) (fam_nonneg _ _ _)
  have rows : slice b y f = fun a => ∑ i, b.repr (e i) (f a) • fun c => e.repr (y c) i := by
    funext a c
    have := congrArg (fun v => b.repr v (f a)) (e.sum_repr (y c))
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at this
    change b.repr (y c) (f a) = _
    rw [← this, Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have ex : (slice b y f).det = ∑ h : Fin j → Fin n, (∏ a, b.repr (e (h a)) (f a))*(slice e y h).det := by
    rw [rows]
    have := (Matrix.detRowAlternating (n := Fin j) (R := K)).toMultilinearMap.map_sum
      (g := fun a i => b.repr (e i) (f a) • fun c => e.repr (y c) i)
    refine this.trans (sum_congr rfl fun h _ => ?_)
    exact (Matrix.detRowAlternating (n := Fin j) (R := K)).toMultilinearMap.map_smul_univ _ _
  rw [← le_div_iff₀ (Real.exp_pos _), ex]
  refine norm_sum_le_of _ _ (div_nonneg (fam_nonneg _ _ _) (Real.exp_pos _).le) fun h _ => ?_
  rw [le_div_iff₀ (Real.exp_pos _), norm_mul, norm_prod]
  have each (a : Fin j) : ‖b.repr (e (h a)) (f a)‖*Real.exp (u (f a)) ≤ Real.exp (w (h a)) := by
    have := (coord_le b u (e (h a)) (f a)).trans (h' (e (h a)))
    rwa [wnorm_basis] at this
  calc (∏ a, ‖b.repr (e (h a)) (f a)‖)*‖(slice e y h).det‖*Real.exp (∑ a, u (f a))
      = (∏ a, ‖b.repr (e (h a)) (f a)‖*Real.exp (u (f a)))*‖(slice e y h).det‖ := by
        rw [prod_mul_distrib, ← Real.exp_sum]; ring
    _ ≤ (∏ a, Real.exp (w (h a)))*‖(slice e y h).det‖ :=
        mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => by positivity) fun a _ => each a) (norm_nonneg _)
    _ = ‖(slice e y h).det‖*Real.exp (∑ a, w (h a)) := by rw [← Real.exp_sum, mul_comm]
    _ ≤ _ := fam_ge e w y h

theorem fam_congr {j : ℕ} {b e : Basis (Fin n) K W} {u w : Fin n → ℝ} (h : wnorm b u = wnorm e w)
    (y : Fin j → W) : fam b u y = fam e w y :=
  le_antisymm (fam_mono (fun v => (congrFun h v).le) y) (fam_mono (fun v => (congrFun h v).ge) y)

/-- Hadamard's inequality for a family. -/
theorem fam_le {j : ℕ} (b : Basis (Fin n) K W) (u : Fin n → ℝ) (y : Fin j → W) :
    fam b u y ≤ ∏ a, wnorm b u (y a) := by
  refine Real.iSup_le (fun f => ?_) (prod_nonneg fun _ _ => wnorm_nonneg _ _ _)
  obtain ⟨π, hπ⟩ := det_le (slice b y f)
  calc _ ≤ (∏ i, ‖slice b y f (π i) i‖)*Real.exp (∑ a, u (f a)) :=
        mul_le_mul_of_nonneg_right hπ (Real.exp_pos _).le
    _ = ∏ i, ‖b.repr (y i) (f (π i))‖*Real.exp (u (f (π i))) := by
        rw [prod_mul_distrib, ← Real.exp_sum, Equiv.sum_comp π fun a => u (f a)]
        rfl
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => coord_le b u _ _

theorem slice_one {j : ℕ} (e : Basis (Fin n) K W) {f : Fin j → Fin n} (inj : Function.Injective f) :
    slice e (e ∘ f) f = 1 := by
  funext a c
  change e.repr (e (f c)) (f a) = _
  rw [Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  simp only [inj.eq_iff]

/-- The wedge of a part of an orthogonal basis. -/
theorem fam_basis {j : ℕ} (e : Basis (Fin n) K W) (w : Fin n → ℝ) {f : Fin j → Fin n}
    (inj : Function.Injective f) : fam e w (e ∘ f) = Real.exp (∑ a, w (f a)) := by
  refine le_antisymm ((fam_le e w _).trans (le_of_eq ?_)) ?_
  · rw [Real.exp_sum]
    exact prod_congr rfl fun a _ => wnorm_basis e w (f a)
  · have := fam_ge e w (e ∘ f) f
    rwa [slice_one e inj, Matrix.det_one, norm_one, one_mul] at this

/-- The wedge of a family grows at most by the sum of some differences of the weights. -/
theorem fam_move {j : ℕ} (b : Basis (Fin n) K W) (u u' : Fin n → ℝ) (y : Fin j → W) (h : 0 < fam b u' y) :
    ∃ f : Fin j → Fin n, Function.Injective f ∧ 0 < fam b u y ∧
      Real.log (fam b u' y) ≤ Real.log (fam b u y)+∑ a, (u' (f a)-u (f a)) := by
  have ne : Nonempty (Fin j → Fin n) := by
    by_contra no
    rw [not_nonempty_iff] at no
    rw [fam, Real.iSup_of_isEmpty] at h
    exact lt_irrefl _ h
  obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin j → Fin n => ‖(slice b y f).det‖*Real.exp (∑ a, u' (f a)))
  have hf : ‖(slice b y f).det‖*Real.exp (∑ a, u' (f a)) = fam b u' y := hf
  have d0 : 0 < ‖(slice b y f).det‖ := by
    rw [← hf] at h
    exact pos_of_mul_pos_left h (Real.exp_pos _).le
  have low := fam_ge b u y f
  have p : 0 < ‖(slice b y f).det‖*Real.exp (∑ a, u (f a)) := by positivity
  refine ⟨f, fun a c hac => ?_, p.trans_le low, ?_⟩
  · by_contra n
    refine d0.ne' (norm_eq_zero.mpr (Matrix.det_zero_of_row_eq n ?_))
    funext c'
    simp only [slice, hac]
  · have := Real.log_le_log p low
    rw [Real.log_mul d0.ne' (Real.exp_ne_zero _), Real.log_exp] at this
    rw [← hf, Real.log_mul d0.ne' (Real.exp_ne_zero _), Real.log_exp, sum_sub_distrib]
    linarith

theorem sub_sums {e b c : Basis (Fin n) K W} {w w'' u u' v' v'' : Fin n → ℝ} (h : wnorm e w = wnorm b u)
    (h' : wnorm b u' = wnorm c v') (h'' : wnorm e w'' = wnorm c v'') (J : Finset (Fin n)) :
    ∃ J₁ J₂ : Finset (Fin n), J₁.card = J.card ∧ J₂.card = J.card ∧
      ∑ i ∈ J, (w'' i-w i) ≤ ∑ i ∈ J₁, (u' i-u i)+∑ i ∈ J₂, (v'' i-v' i) := by
  let f : Fin J.card → Fin n := fun a => (J.equivFin.symm a).val
  have inj : Function.Injective f := Subtype.val_injective.comp J.equivFin.symm.injective
  have s (g : Fin n → ℝ) : ∑ a, g (f a) = ∑ i ∈ J, g i := by
    rw [← J.sum_coe_sort]
    exact (J.equivFin.symm.sum_comp fun x : J => g x)
  have t₁ := fam_basis e w inj
  have t₂ := fam_basis e w'' inj
  rw [fam_congr h] at t₁
  rw [fam_congr h''] at t₂
  obtain ⟨g₂, i₂, p₂, m₂⟩ := fam_move c v' v'' (e ∘ f) (by rw [t₂]; exact Real.exp_pos _)
  rw [← fam_congr h'] at p₂ m₂
  obtain ⟨g₁, i₁, -, m₁⟩ := fam_move b u u' (e ∘ f) p₂
  rw [t₂, Real.log_exp, s] at m₂
  rw [t₁, Real.log_exp, s] at m₁
  refine ⟨univ.map ⟨g₁, i₁⟩, univ.map ⟨g₂, i₂⟩, by simp, by simp, ?_⟩
  rw [sum_map, sum_map, sum_sub_distrib]
  simp only [Function.Embedding.coeFn_mk]
  linarith

/-- The triangle inequality for the lengths of the differences of the weights. -/
theorem triangle {e b c : Basis (Fin n) K W} {w w'' u u' v' v'' : Fin n → ℝ} (h : wnorm e w = wnorm b u)
    (h' : wnorm b u' = wnorm c v') (h'' : wnorm e w'' = wnorm c v'') :
    Real.sqrt (∑ i, (w'' i-w i)^2) ≤ Real.sqrt (∑ i, (u' i-u i)^2)+Real.sqrt (∑ i, (v'' i-v' i)^2) := by
  refine length_le _ _ _ (sub_sums h h' h'') ?_
  have all {J : Finset (Fin n)} (h : J.card = (univ : Finset (Fin n)).card) : J = univ :=
    (card_eq_iff_eq_univ J).mp (h.trans card_univ)
  obtain ⟨J₁, J₂, c₁, c₂, le⟩ := sub_sums h h' h'' univ
  obtain ⟨J₃, J₄, c₃, c₄, ge⟩ := sub_sums h'' h'.symm h univ
  rw [all c₁, all c₂] at le
  rw [all c₃, all c₄] at ge
  simp only [sum_sub_distrib] at le ge ⊢
  linarith
/-- The difference of the volumes of two norms does not depend on the frames. -/
theorem sum_change {b c e : Basis (Fin n) K W} {u u' v ζ ζ' w : Fin n → ℝ} (h : wnorm c v = wnorm b u)
    (hζ : wnorm c ζ = wnorm e ζ') (h' : wnorm b u' = wnorm e w) :
    ∑ i, (w i-ζ' i) = ∑ i, (v i-ζ i)+∑ i, (u' i-u i) := by
  have all {J : Finset (Fin n)} (h : J.card = (univ : Finset (Fin n)).card) : J = univ :=
    (card_eq_iff_eq_univ J).mp (h.trans card_univ)
  obtain ⟨J₁, J₂, c₁, c₂, le⟩ := sub_sums hζ.symm h h'.symm univ
  obtain ⟨J₃, J₄, c₃, c₄, ge⟩ := sub_sums h'.symm h.symm hζ.symm univ
  rw [all c₁, all c₂] at le
  rw [all c₃, all c₄] at ge
  simp only [sum_sub_distrib] at le ge ⊢
  linarith
end Family
end HarmonicMaps
