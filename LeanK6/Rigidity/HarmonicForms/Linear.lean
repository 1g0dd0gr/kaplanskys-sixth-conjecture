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

public import LeanK6.Rigidity.HarmonicForms.Limit
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

/-! §4.1. Surjectivity of second order operators on the smooth equivariant
functions, by successive approximation: from the operator with a large
negative constant to a first order perturbation with an a priori bound. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open Topology Filter Module Metric Set
open scoped ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →* (V →L[ℝ] V)}

theorem nm_le_of_ball {u : N.sect ρ} {k : ℕ} {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ i, Below k (ball 0 2) (fun x => u.1 (N.c i x)) M) : N.nm ρ k u ≤ M := by
  refine nm_le M0 fun i j hj x hx => ?_
  have c : ContinuousOn (fun x => iteratedFDeriv ℝ j (fun x => u.1 (N.c i x)) x) (ball 0 4) := by
    have := (u.2.1 i).continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      isOpen_ball.uniqueDiffOn
    exact this.congr fun x hx => (iteratedFDerivWithin_of_isOpen _ isOpen_ball hx).symm
  have cl : x ∈ closure (ball (0 : W) 2) := by rwa [closure_ball _ (by norm_num)]
  have ca := (c.continuousAt (isOpen_ball.mem_nhds (two_sub hx))).norm
  have ne : (𝓝[ball (0 : W) 2] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  exact le_of_tendsto (ca.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun y hy => h i j hj y hy)

/-- The limit of a bounded family, with its seminorms. -/
theorem compact' [FiniteDimensional ℝ V] (𝒰 : Ultrafilter ℕ) (u : ℕ → N.sect ρ)
    (bd : ∀ k, ∃ M, ∀ m, N.nm ρ k (u m) ≤ M) : ∃ v : N.sect ρ,
      (∀ p, Tendsto (fun m => (u m).1 p) 𝒰 (𝓝 (v.1 p))) ∧
      ∀ k M, 0 ≤ M → (∀ᶠ m in (𝒰 : Filter ℕ), N.nm ρ k (u m) ≤ M) → N.nm ρ k v ≤ M := by
  obtain ⟨v,hv,dv⟩ := compact 𝒰 u bd
  refine ⟨v,hv,fun k M M0 h => nm_le_of_ball M0 fun i j hj x hx => ?_⟩
  refine le_of_tendsto (dv j i x hx).norm ?_
  filter_upwards [h] with m hm
  exact (nm_spec (u m) k i j hj x (ball_subset_closedBall hx)).trans hm

theorem nm_sep {u : N.sect ρ} (h : N.nm ρ 0 u ≤ 0) : u = 0 := by
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  have h₁ := (nm_spec u 0 i).point (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))
  have h₂ : u.1 (N.c i x) = 0 := norm_le_zero_iff.mp (h₁.trans h)
  rw [u.2.2,h₂,map_zero]; rfl

/-- Series which converge in all seminorms. -/
theorem complete [FiniteDimensional ℝ V] (v : ℕ → N.sect ρ)
    (h : ∀ k, Summable fun m => N.nm ρ k (v m)) :
    ∃ u, ∀ k, Tendsto (fun M => N.nm ρ k (u-∑ m ∈ Finset.range M, v m)) atTop (𝓝 0) := by
  set s : ℕ → N.sect ρ := fun M => ∑ m ∈ Finset.range M, v m with hs
  have diff : ∀ k M l, M ≤ l → N.nm ρ k (s l-s M) ≤ ∑' m, N.nm ρ k (v (m+M)) := by
    intro k M l hl
    have e : s l-s M = ∑ m ∈ Finset.range (l-M), v (m+M) := by
      simp only [hs]
      rw [← Finset.sum_range_add_sum_Ico _ hl,add_sub_cancel_left,Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => by rw [add_comm]
    rw [e]
    refine (Finset.le_sum_of_subadditive (N.nm ρ k) (map_zero _).le (map_add_le_add _) _ _).trans ?_
    exact ((summable_nat_add_iff M).mpr (h k)).sum_le_tsum _ fun m _ => apply_nonneg _ _
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have at' : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨u,hu,-⟩ := compact' 𝒰 s fun k => ⟨∑' m, N.nm ρ k (v (m+0)),fun m => by
    have := diff k 0 m (Nat.zero_le _)
    simpa [hs] using this⟩
  refine ⟨u,fun k => ?_⟩
  have bound : ∀ M, N.nm ρ k (u-s M) ≤ ∑' m, N.nm ρ k (v (m+M)) := by
    intro M
    obtain ⟨w,hw,bw⟩ := compact' 𝒰 (fun l => s l-s M) fun k => by
      obtain ⟨A,hA⟩ : ∃ A, ∀ m, N.nm ρ k (s m) ≤ A := ⟨∑' m, N.nm ρ k (v (m+0)),fun m => by
        have := diff k 0 m (Nat.zero_le _)
        simpa [hs] using this⟩
      exact ⟨A+N.nm ρ k (s M),fun m => (map_sub_le_add _ _ _).trans (by
        have := hA m; linarith)⟩
    have e : w = u-s M := Subtype.ext (funext fun p =>
      tendsto_nhds_unique (hw p) ((hu p).sub_const _))
    rw [← e]
    refine bw k _ (tsum_nonneg fun m => apply_nonneg _ _) ?_
    exact at' (eventually_atTop.mpr ⟨M,fun l hl => diff k M l hl⟩)
  exact squeeze_zero (fun M => apply_nonneg _ _) bound (tendsto_sum_nat_add fun m => N.nm ρ k (v m))

/-- Successive approximation. -/
theorem surj_of_approx [FiniteDimensional ℝ V] (L : N.sect ρ →ₗ[ℝ] N.sect ρ) {B : ℝ}
    (bL : ∀ u, N.nm ρ 0 (L u) ≤ B*N.nm ρ 2 u) {C D : ℕ → ℝ}
    (h : ∀ f, ∃ u, N.nm ρ 0 (f-L u) ≤ 1/2*N.nm ρ 0 f ∧
      (∀ k, N.nm ρ (k+1) (f-L u) ≤ 1/4*N.nm ρ (k+1) f+C k*N.nm ρ k f) ∧
        ∀ k, N.nm ρ k u ≤ D k*N.nm ρ k f) : Function.Surjective L := by
  intro f
  choose R h₀ h₁ h₂ using h
  let F : ℕ → N.sect ρ := fun m => (fun g => g-L (R g))^[m] f
  have F0 : F 0 = f := rfl
  have Fs : ∀ m, F (m+1) = F m-L (R (F m)) := fun m => Function.iterate_succ_apply' _ _ _
  have decay : ∀ k, ∃ A, 0 ≤ A ∧ ∀ m, N.nm ρ k (F m) ≤ A*(1/2)^m := by
    intro k
    induction k with
    | zero =>
      refine ⟨N.nm ρ 0 f,apply_nonneg _ _,fun m => ?_⟩
      induction m with
      | zero => simp [F0]
      | succ m ih =>
        rw [Fs]
        refine (h₀ (F m)).trans ?_
        rw [pow_succ]; linarith
    | succ k ih =>
      obtain ⟨A,A0,hA⟩ := ih
      refine ⟨max (N.nm ρ (k+1) f) (4*(|C k| * A)),le_max_of_le_left (apply_nonneg _ _),fun m => ?_⟩
      set E := max (N.nm ρ (k+1) f) (4*(|C k| * A))
      induction m with
      | zero =>
        rw [F0,pow_zero,mul_one]; exact le_max_left (N.nm ρ (k+1) f) (4*(|C k| * A))
      | succ m ih =>
        rw [Fs]
        refine (h₁ (F m) k).trans ?_
        have p : (0 : ℝ) < (1/2)^m := by positivity
        have s₁ : C k*N.nm ρ k (F m) ≤ |C k| * A*(1/2)^m := by
          calc C k*N.nm ρ k (F m) ≤ |C k| * N.nm ρ k (F m) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)
            _ ≤ |C k| * (A*(1/2)^m) := mul_le_mul_of_nonneg_left (hA m) (abs_nonneg _)
            _ = _ := by ring
        have s₂ : 4*(|C k| * A) ≤ E := le_max_right _ _
        have s₃ := mul_le_mul_of_nonneg_right s₂ p.le
        rw [pow_succ]; linarith
  have geo : ∀ k, Summable fun m => N.nm ρ k (R (F m)) := by
    intro k
    obtain ⟨A,A0,hA⟩ := decay k
    have g : Summable fun m : ℕ => |D k| * A*(1/2 : ℝ)^m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => apply_nonneg _ _) (fun m => ?_) g
    calc N.nm ρ k (R (F m)) ≤ D k*N.nm ρ k (F m) := h₂ (F m) k
      _ ≤ |D k| * N.nm ρ k (F m) := mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)
      _ ≤ |D k| * (A*(1/2)^m) := mul_le_mul_of_nonneg_left (hA m) (abs_nonneg _)
      _ = _ := by ring
  obtain ⟨u,hu⟩ := complete _ geo
  refine ⟨u,(sub_eq_zero.mp (nm_sep ?_)).symm⟩
  have tele : ∀ M, L (∑ m ∈ Finset.range M, R (F m)) = f-F M := by
    intro M
    induction M with
    | zero => simp [F0]
    | succ M ih => rw [Finset.sum_range_succ,map_add,ih,Fs]; abel
  have bound : ∀ M, N.nm ρ 0 (f-L u) ≤ N.nm ρ 0 (F M)+
      B*N.nm ρ 2 (u-∑ m ∈ Finset.range M, R (F m)) := by
    intro M
    have e : f-L u = F M-L (u-∑ m ∈ Finset.range M, R (F m)) := by
      rw [map_sub,tele]; abel
    rw [e]
    exact (map_sub_le_add _ _ _).trans (add_le_add le_rfl (bL _))
  obtain ⟨A,A0,hA⟩ := decay 0
  have t₁ : Tendsto (fun M => N.nm ρ 0 (F M)) atTop (𝓝 0) := by
    refine squeeze_zero (fun M => apply_nonneg _ _) hA ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).const_mul A
  have t := t₁.add ((hu 2).const_mul B)
  rw [mul_zero,add_zero] at t
  exact ge_of_tendsto t (Eventually.of_forall bound)

/-- Operators of order at most one. -/
def Low (T : N.sect ρ →ₗ[ℝ] N.sect ρ) : Prop :=
  ∀ k, ∃ C, 0 ≤ C ∧ ∀ u, N.nm ρ k (T u) ≤ C*N.nm ρ (k+1) u

theorem Low.add {T T' : N.sect ρ →ₗ[ℝ] N.sect ρ} (h : Low T) (h' : Low T') : Low (T+T') := by
  intro k
  obtain ⟨C,C0,hC⟩ := h k
  obtain ⟨C',C0',hC'⟩ := h' k
  refine ⟨C+C',by positivity,fun u => ?_⟩
  refine (map_add_le_add (N.nm ρ k) (T u) (T' u)).trans ?_
  have := hC u; have := hC' u
  linarith

variable (N ρ) in
/-- Multiplication by a constant. -/
def scal (r : ℝ) : N.sect ρ →ₗ[ℝ] N.sect ρ := r • LinearMap.id

theorem scal_apply (r : ℝ) (u : N.sect ρ) : N.scal ρ r u = r • u := rfl

theorem low_scalar (r : ℝ) : Low (N.scal ρ r) := by
  refine fun k => ⟨|r|,abs_nonneg _,fun u => ?_⟩
  change N.nm ρ k (r • u) ≤ _
  rw [map_smul_eq_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (nm_mono (Nat.le_succ k) u) (abs_nonneg _)

theorem elliptic_low {T : N.sect ρ →ₗ[ℝ] N.sect ρ} (h : Low T) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : N.sect ρ,
      N.nm ρ (k+1) u ≤ ε*N.nm ρ k ((N.Lap ρ+T) u)+C*N.nm ρ k u := by
  obtain ⟨A,A0,hA⟩ := h k
  set ε' := min (ε/2) (1/(2*(A+1)))
  have pε' : 0 < ε' := by positivity
  obtain ⟨C,C0,hC⟩ := N.elliptic ρ k pε'
  refine ⟨2*C,by positivity,fun u => ?_⟩
  have h₁ : N.nm ρ k (N.Lap ρ u) ≤ N.nm ρ k ((N.Lap ρ+T) u)+A*N.nm ρ (k+1) u := by
    have e : N.Lap ρ u = (N.Lap ρ+T) u-T u := (add_sub_cancel_right _ _).symm
    rw [e]
    exact (map_sub_le_add _ _ _).trans (add_le_add le_rfl (hA u))
  have P0 : 0 ≤ N.nm ρ k ((N.Lap ρ+T) u) := apply_nonneg _ _
  have Q0 : 0 ≤ N.nm ρ (k+1) u := apply_nonneg _ _
  have h₂ := hC u
  have h₃ := mul_le_mul_of_nonneg_left h₁ pε'.le
  have h₄ : ε'*(A*N.nm ρ (k+1) u) ≤ 1/2*N.nm ρ (k+1) u := by
    have : ε'*A ≤ 1/2 := by
      calc ε'*A ≤ 1/(2*(A+1))*A := mul_le_mul_of_nonneg_right (min_le_right _ _) A0
        _ = 1/2*(A/(A+1)) := by field_simp
        _ ≤ 1/2*1 := by
            have : A/(A+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
        _ = _ := by ring
    calc ε'*(A*N.nm ρ (k+1) u) = ε'*A*N.nm ρ (k+1) u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this Q0
  have h₅ : ε'*N.nm ρ k ((N.Lap ρ+T) u) ≤ ε/2*N.nm ρ k ((N.Lap ρ+T) u) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) P0
  linarith

/-- The bounds for solutions in all orders. -/
theorem regular {T : N.sect ρ →ₗ[ℝ] N.sect ρ} (h : Low T) {c : ℝ}
    (hc : ∀ u, N.nm ρ 0 u ≤ c*N.nm ρ 0 ((N.Lap ρ+T) u)) (k : ℕ) : ∃ D, 0 ≤ D ∧ ∀ u : N.sect ρ,
      N.nm ρ (k+1) u ≤ D*N.nm ρ k ((N.Lap ρ+T) u) := by
  induction k with
  | zero =>
    obtain ⟨C,C0,hC⟩ := elliptic_low h 0 one_pos
    refine ⟨1+C*|c|,by positivity,fun u => (hC u).trans ?_⟩
    have F0 : 0 ≤ N.nm ρ 0 ((N.Lap ρ+T) u) := apply_nonneg _ _
    have h₁ := (hc u).trans (mul_le_mul_of_nonneg_right (le_abs_self c) F0)
    have h₂ := mul_le_mul_of_nonneg_left h₁ C0
    linarith
  | succ k ih =>
    obtain ⟨D,D0,hD⟩ := ih
    obtain ⟨C,C0,hC⟩ := elliptic_low h (k+1) one_pos
    refine ⟨1+C*D,by positivity,fun u => (hC u).trans ?_⟩
    have h₁ := (hD u).trans (mul_le_mul_of_nonneg_left (nm_mono (Nat.le_succ k) _) D0)
    have h₂ := mul_le_mul_of_nonneg_left h₁ C0
    linarith

theorem low_bound {T : N.sect ρ →ₗ[ℝ] N.sect ρ} (h : Low T) : ∃ B, 0 ≤ B ∧
    ∀ u, N.nm ρ 0 ((N.Lap ρ+T) u) ≤ B*N.nm ρ 2 u := by
  obtain ⟨C,C0,hC⟩ := N.lap_bound ρ 0
  obtain ⟨C',C0',hC'⟩ := h 0
  refine ⟨C+C',by positivity,fun u => ?_⟩
  refine (map_add_le_add (N.nm ρ 0) (N.Lap ρ u) (T u)).trans ?_
  have h₁ := hC u
  have h₂ := (hC' u).trans (mul_le_mul_of_nonneg_left (nm_mono (by norm_num : 0+1 ≤ 2) u) C0')
  linarith

/-- A perturbation of order one which is small in the supremum norm. -/
theorem surj_step [FiniteDimensional ℝ V] {T E : N.sect ρ →ₗ[ℝ] N.sect ρ} (hT : Low T) (hE : Low E)
    {c : ℝ} (hc : ∀ u, N.nm ρ 0 u ≤ c*N.nm ρ 0 ((N.Lap ρ+T) u))
    (surj : Function.Surjective (N.Lap ρ+T))
    (small : ∀ u, N.nm ρ 0 (E u) ≤ 1/2*N.nm ρ 0 ((N.Lap ρ+T) u)) :
    Function.Surjective (N.Lap ρ+(T+E)) := by
  obtain ⟨B,-,hB⟩ := low_bound (hT.add hE)
  choose D D0 hD using fun k => regular hT hc k
  choose A A0 hA using fun k => hE k
  choose G G0 hG using fun k => elliptic_low hT (k+1) (ε := 1/(4*(A (k+1)+1))) (by
    have := A0 (k+1); positivity)
  refine surj_of_approx _ hB (C := fun k => A (k+1)*(G k*D k)) (D := fun k => |c| + ∑ i ∈ Finset.range k, D i)
    fun f => ?_
  obtain ⟨u,rfl⟩ := surj f
  have e : (N.Lap ρ+T) u-(N.Lap ρ+(T+E)) u = -(E u) := by
    change (N.Lap ρ u+T u)-(N.Lap ρ u+(T u+E u)) = _
    abel
  refine ⟨u,?_,fun k => ?_,fun k => ?_⟩
  · rw [e,map_neg_eq_map]; exact small u
  · rw [e,map_neg_eq_map]
    have F0 : 0 ≤ N.nm ρ (k+1) ((N.Lap ρ+T) u) := apply_nonneg _ _
    have a0 := A0 (k+1)
    have h₁ := mul_le_mul_of_nonneg_left (hG k u) a0
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD k u) (G0 k)) a0
    have h₃ : A (k+1)*(1/(4*(A (k+1)+1))*N.nm ρ (k+1) ((N.Lap ρ+T) u)) ≤
        1/4*N.nm ρ (k+1) ((N.Lap ρ+T) u) := by
      have : A (k+1)*(1/(4*(A (k+1)+1))) ≤ 1/4 := by
        rw [mul_one_div,div_le_iff₀ (by positivity)]; linarith
      calc _ = A (k+1)*(1/(4*(A (k+1)+1)))*N.nm ρ (k+1) ((N.Lap ρ+T) u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this F0
    have h₄ := hA (k+1) u
    calc N.nm ρ (k+1) (E u) ≤ _ := h₄
      _ ≤ _ := h₁
      _ = A (k+1)*(1/(4*(A (k+1)+1))*N.nm ρ (k+1) ((N.Lap ρ+T) u))+
          A (k+1)*(G k*N.nm ρ (k+1) u) := by ring
      _ ≤ _ := by
          refine (add_le_add h₃ h₂).trans (le_of_eq ?_)
          ring
  · have F0 : 0 ≤ N.nm ρ k ((N.Lap ρ+T) u) := apply_nonneg _ _
    cases k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,add_zero]
      exact (hc u).trans (mul_le_mul_of_nonneg_right (le_abs_self c) F0)
    | succ k =>
      refine (hD k u).trans ?_
      have s₁ := Finset.single_le_sum (f := D) (fun i _ => D0 i) (Finset.self_mem_range_succ k)
      have s₂ := nm_mono (Nat.le_succ k) ((N.Lap ρ+T) u)
      calc D k*N.nm ρ k ((N.Lap ρ+T) u) ≤ D k*N.nm ρ (k+1) ((N.Lap ρ+T) u) :=
            mul_le_mul_of_nonneg_left s₂ (D0 k)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by have := abs_nonneg c; linarith) F0

/-- The operator minus a large constant is invertible, with the bound of the
maximum principle. -/
def Resolvent (N : Net Γ X W) (ρ : Γ →* (V →L[ℝ] V)) : Prop :=
  ∃ l C, 0 < l ∧ 0 ≤ C ∧ ∀ t, l ≤ t →
    Function.Surjective (N.Lap ρ+N.scal ρ (-t)) ∧
      ∀ u, t*N.nm ρ 0 u ≤ C*N.nm ρ 0 ((N.Lap ρ+N.scal ρ (-t)) u)

/-- A perturbation of order one with an a priori bound in the supremum norm
is surjective. -/
theorem linear [FiniteDimensional ℝ V] (R : N.Resolvent ρ) {T : N.sect ρ →ₗ[ℝ] N.sect ρ}
    (hT : Low T) {c : ℝ} (hc : ∀ t, 0 ≤ t → ∀ u,
      N.nm ρ 0 u ≤ c*N.nm ρ 0 ((N.Lap ρ+(T+N.scal ρ (-t))) u)) :
    Function.Surjective (N.Lap ρ+T) := by
  obtain ⟨l,C,l0,C0,hR⟩ := R
  -- a large constant
  have start : ∃ t, 0 ≤ t ∧ Function.Surjective (N.Lap ρ+(T+N.scal ρ (-t))) := by
    obtain ⟨A,A0,hA⟩ := hT 0
    obtain ⟨G,G0,hG⟩ := N.elliptic ρ 0 (ε := 1/(4*(A+1)*(1+C))) (by positivity)
    set t := l+4*A*G*C with ht
    have lt : l ≤ t := le_add_of_nonneg_right (by positivity)
    have t0 : 0 < t := l0.trans_le lt
    obtain ⟨surj,b⟩ := hR t lt
    refine ⟨t,t0.le,?_⟩
    rw [add_comm T]
    refine surj_step (low_scalar (-t)) hT (c := C/t) (fun u => ?_) surj fun u => ?_
    · rw [div_mul_eq_mul_div,le_div_iff₀ t0,mul_comm]; exact b u
    · set F := N.nm ρ 0 ((N.Lap ρ+N.scal ρ (-t)) u)
      have F0 : 0 ≤ F := apply_nonneg _ _
      have b' := b u
      have h₁ : N.nm ρ 0 (N.Lap ρ u) ≤ (1+C)*F := by
        have e : N.Lap ρ u = (N.Lap ρ+N.scal ρ (-t)) u+t • u := by
          change _ = N.Lap ρ u+(-t) • u+t • u
          rw [add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero]
        rw [e]
        refine (map_add_le_add _ _ _).trans ?_
        rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos t0]
        linarith
      have h₂ := (hA u).trans (mul_le_mul_of_nonneg_left (hG u) A0)
      have h₃ : A*(1/(4*(A+1)*(1+C))*N.nm ρ 0 (N.Lap ρ u)) ≤ 1/4*F := by
        calc _ ≤ A*(1/(4*(A+1)*(1+C))*((1+C)*F)) := by gcongr
          _ = 1/4*(A/(A+1))*F := by field_simp
          _ ≤ 1/4*1*F := by
              have : A/(A+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              gcongr
          _ = _ := by ring
      have h₄ : A*(G*N.nm ρ 0 u) ≤ 1/4*F := by
        have h₅ : N.nm ρ 0 u ≤ C*F/t := by rw [le_div_iff₀ t0,mul_comm]; exact b'
        calc _ ≤ A*(G*(C*F/t)) := by gcongr
          _ = 1/4*F*(4*A*G*C/t) := by field_simp
          _ ≤ 1/4*F*1 := by
              have : 4*A*G*C/t ≤ 1 := (div_le_one t0).mpr (by linarith)
              gcongr
          _ = _ := mul_one _
      linarith
  obtain ⟨t,t0,surj⟩ := start
  set δ := 1/(2*(|c|+1))
  have pδ : 0 < δ := by positivity
  have down : ∀ n : ℕ, Function.Surjective
      (N.Lap ρ+(T+N.scal ρ (-(max (t-n*δ) 0)))) := by
    intro n
    induction n with
    | zero => simpa [max_eq_left t0] using surj
    | succ n ih =>
      set s := max (t-n*δ) 0
      set s' := max (t-((n+1 : ℕ) : ℝ)*δ) 0
      have s0 : 0 ≤ s := le_max_right _ _
      have near : |s-s'| ≤ δ := by
        have := abs_max_sub_max_le_abs (t-n*δ) (t-((n+1 : ℕ) : ℝ)*δ) 0
        refine this.trans (le_of_eq ?_)
        have : t-n*δ-(t-((n+1 : ℕ) : ℝ)*δ) = δ := by push_cast; ring
        rw [this,abs_of_pos pδ]
      have := surj_step (hT.add (low_scalar (-s))) (low_scalar (s-s')) (hc s s0) ih fun u => ?_
      · have e : T+N.scal ρ (-s)+N.scal ρ (s-s') = T+N.scal ρ (-s') := by
          simp only [scal]; module
        rwa [e] at this
      · change N.nm ρ 0 ((s-s') • u) ≤ _
        rw [map_smul_eq_mul,Real.norm_eq_abs]
        set F := N.nm ρ 0 ((N.Lap ρ+(T+N.scal ρ (-s))) u)
        have F0 : 0 ≤ F := apply_nonneg _ _
        have h₁ := (hc s s0 u).trans (mul_le_mul_of_nonneg_right (le_abs_self c) F0)
        calc |s-s'| * N.nm ρ 0 u ≤ δ*(|c| * F) :=
              mul_le_mul near h₁ (apply_nonneg _ _) pδ.le
          _ = 1/2*(|c|/(|c|+1))*F := by simp only [δ]; field_simp
          _ ≤ 1/2*1*F := by
              have : |c|/(|c|+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
              gcongr
          _ = _ := by ring
  obtain ⟨n,hn⟩ := exists_nat_ge (t/δ)
  have z : max (t-n*δ) 0 = 0 := max_eq_right (by
    rw [div_le_iff₀ pδ] at hn; linarith)
  have := down n
  have e₀ : N.scal ρ 0 = 0 := zero_smul ℝ _
  rw [z,neg_zero,e₀,add_zero] at this
  exact this

end LeanK6.PeriodMaps.Harmonic.Elliptic.Net
end
