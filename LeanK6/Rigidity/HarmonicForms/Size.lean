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

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false

/-! §4.1. Bounds for all derivatives up to a given order on a set. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set
open scoped ContDiff

variable {W V V₁ V₂ V₃ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- The derivatives of order at most `k` are bounded by `M` on `B`. -/
def Below (k : ℕ) (B : Set W) (f : W → V) (M : ℝ) : Prop :=
  ∀ j ≤ k, ∀ x ∈ B, ‖iteratedFDeriv ℝ j f x‖ ≤ M

variable {k : ℕ} {A B U : Set W} {f g : W → V} {M M' : ℝ}

theorem Below.mono (h : Below k B f M) {k' : ℕ} (hk : k' ≤ k) (hA : A ⊆ B) (hM : M ≤ M') :
    Below k' A f M' := fun j hj x hx => (h j (hj.trans hk) x (hA hx)).trans hM

theorem Below.point (h : Below k B f M) {x : W} (hx : x ∈ B) : ‖f x‖ ≤ M := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact h 0 (Nat.zero_le _) x hx

theorem below_zero : Below 0 B f M ↔ ∀ x ∈ B, ‖f x‖ ≤ M := by
  refine ⟨fun h x hx => h.point hx,fun h j hj x hx => ?_⟩
  obtain rfl := Nat.le_zero.mp hj
  rw [norm_iteratedFDeriv_zero]; exact h x hx

theorem below_succ : Below (k+1) B f M ↔ (∀ x ∈ B, ‖f x‖ ≤ M) ∧ Below k B (fderiv ℝ f) M := by
  refine ⟨fun h => ⟨fun x hx => h.point hx,fun j hj x hx => ?_⟩,fun h j hj x hx => ?_⟩
  · rw [norm_iteratedFDeriv_fderiv]; exact h _ (Nat.succ_le_succ hj) x hx
  · cases j with
    | zero => rw [norm_iteratedFDeriv_zero]; exact h.1 x hx
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv]; exact h.2 j (Nat.le_of_succ_le_succ hj) x hx

theorem Below.congr (h : Below k B f M) (oU : IsOpen U) (hU : B ⊆ U) (e : EqOn g f U) :
    Below k B g M := fun j hj x hx => by
  have : g =ᶠ[𝓝 x] f := e.eventuallyEq_of_mem (oU.mem_nhds (hU hx))
  rw [(this.iteratedFDeriv ℝ j).self_of_nhds]; exact h j hj x hx

theorem Below.nonneg (h : Below k B f M) {x : W} (hx : x ∈ B) : 0 ≤ M :=
  (norm_nonneg _).trans (h.point hx)

section
variable (oU : IsOpen U) (hU : B ⊆ U)
include oU hU

theorem Below.add (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (h : Below k B f M)
    (h' : Below k B g M') : Below k B (fun x => f x+g x) (M+M') := fun j hj x hx => by
  have o := oU.mem_nhds (hU hx)
  have e := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j)
    ((hf.contDiffAt o).of_le (by exact_mod_cast le_top))
    ((hg.contDiffAt o).of_le (by exact_mod_cast le_top))
  change ‖iteratedFDeriv ℝ j (f+g) x‖ ≤ _
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h j hj x hx) (h' j hj x hx))

theorem Below.map (T : V →L[ℝ] V₁) (hf : ContDiffOn ℝ ∞ f U) (h : Below k B f M) :
    Below k B (fun x => T (f x)) (‖T‖*M) := fun j hj x hx => by
  have o := oU.mem_nhds (hU hx)
  exact (T.norm_iteratedFDeriv_comp_left ((hf.contDiffAt o).of_le (by exact_mod_cast le_top :
    ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞)) le_rfl).trans
      (mul_le_mul_of_nonneg_left (h j hj x hx) (norm_nonneg _))

theorem Below.smul (c : ℝ) (hf : ContDiffOn ℝ ∞ f U) (h : Below k B f M) :
    Below k B (fun x => c • f x) (|c| * M) := fun j hj x hx => by
  have o := oU.mem_nhds (hU hx)
  have e := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (a := c)
    ((hf.contDiffAt o).of_le (by exact_mod_cast le_top))
  change ‖iteratedFDeriv ℝ j (c • f) x‖ ≤ _
  rw [e,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j hj x hx) (abs_nonneg _)

theorem Below.neg (hf : ContDiffOn ℝ ∞ f U) (h : Below k B f M) : Below k B (fun x => -f x) M := by
  have := h.smul oU hU (-1) hf
  simpa only [neg_smul,one_smul,abs_neg,abs_one,one_mul] using this

theorem Below.sub (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (h : Below k B f M)
    (h' : Below k B g M') : Below k B (fun x => f x-g x) (M+M') := by
  have := h.add oU hU hf hg.neg (h'.neg oU hU hg)
  simpa only [sub_eq_add_neg] using this

theorem Below.sum {ι : Type*} (s : Finset ι) {f : ι → W → V} {M : ι → ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) (h : ∀ i ∈ s, Below k B (f i) (M i)) :
    Below k B (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j hj x hx
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add oU hU (hf a (Finset.mem_insert_self _ _))
      (ContDiffOn.sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The product rule. -/
theorem Below.bilin (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {f : W → V₁} {g : W → V₂}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (h : Below k B f M)
    (h' : Below k B g M') : Below k B (fun x => T (f x) (g x)) (‖T‖*2^k*M*M') := by
  intro j hj x hx
  have M0 := h.nonneg hx
  have M0' := h'.nonneg hx
  have e := T.norm_iteratedFDerivWithin_le_of_bilinear hf hg oU.uniqueDiffOn (hU hx) (n := j)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ oU (hU hx)] at e
  refine e.trans ?_
  calc _ ≤ ‖T‖*∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*M*M' := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) T.opNorm_nonneg
        rw [iteratedFDerivWithin_of_isOpen _ oU (hU hx),
          iteratedFDerivWithin_of_isOpen _ oU (hU hx)]
        have ij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact h i (ij.trans hj) x hx
        · exact h' _ ((Nat.sub_le _ _).trans hj) x hx
    _ = ‖T‖*2^j*M*M' := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        have : ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) = 2^j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [this]; ring
    _ ≤ _ := by
        have : (2 : ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) hj
        gcongr

/-- The product rule with only linear growth in the derivatives of top order. -/
theorem Below.tame (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {f : W → V₁} {g : W → V₂} {m m' : ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (h : Below (k+1) B f M)
    (h' : Below (k+1) B g M') (l : Below k B f m) (l' : Below k B g m') :
    Below (k+1) B (fun x => T (f x) (g x)) (‖T‖*(2^(k+1)*m*m'+M*m'+m*M')) := by
  intro j hj x hx
  have M0 := h.nonneg hx
  have M0' := h'.nonneg hx
  have m0 := l.nonneg hx
  have m0' := l'.nonneg hx
  rcases Nat.lt_or_ge j (k+1) with lt | ge
  · refine (Below.bilin oU hU T hf hg l l' j (Nat.lt_succ_iff.mp lt) x hx).trans ?_
    have : (2 : ℝ)^k ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    calc ‖T‖*2^k*m*m' = ‖T‖*(2^k*m*m') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this m0) m0'
        have h₁ := mul_nonneg M0 m0'
        have h₂ := mul_nonneg m0 M0'
        linarith) T.opNorm_nonneg
  obtain rfl : j = k+1 := le_antisymm hj ge
  have e := T.norm_iteratedFDerivWithin_le_of_bilinear hf hg oU.uniqueDiffOn (hU hx) (n := k+1)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ oU (hU hx)] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ T.opNorm_nonneg)
  simp only [iteratedFDerivWithin_of_isOpen _ oU (hU hx)]
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  have mid : ∑ i ∈ Finset.range k, ((k+1).choose (i+1) : ℝ)*‖iteratedFDeriv ℝ (i+1) f x‖*
      ‖iteratedFDeriv ℝ (k+1-(i+1)) g x‖ ≤ 2^(k+1)*m*m' := by
    calc _ ≤ ∑ i ∈ Finset.range k, ((k+1).choose (i+1) : ℝ)*m*m' := by
          refine Finset.sum_le_sum fun i hi => ?_
          have ik := Finset.mem_range.mp hi
          gcongr
          · exact l _ ik x hx
          · exact l' _ (by omega) x hx
      _ = (∑ i ∈ Finset.range k, ((k+1).choose (i+1) : ℝ))*m*m' := by
          rw [Finset.sum_mul,Finset.sum_mul]
      _ ≤ _ := by
          have s : ∑ i ∈ Finset.range (k+1+1), ((k+1).choose i : ℝ) = 2^(k+1) := by
            exact_mod_cast Nat.sum_range_choose (k+1)
          rw [Finset.sum_range_succ,Finset.sum_range_succ'] at s
          have : ∑ i ∈ Finset.range k, ((k+1).choose (i+1) : ℝ) ≤ 2^(k+1) := by
            have h₁ : (0 : ℝ) ≤ ((k+1).choose 0 : ℝ) := Nat.cast_nonneg _
            have h₂ : (0 : ℝ) ≤ ((k+1).choose (k+1) : ℝ) := Nat.cast_nonneg _
            linarith
          gcongr
  have t₁ : ((k+1).choose 0 : ℝ)*‖iteratedFDeriv ℝ 0 f x‖*‖iteratedFDeriv ℝ (k+1-0) g x‖ ≤
      m*M' := by
    rw [Nat.choose_zero_right,Nat.cast_one,one_mul]
    exact mul_le_mul (l 0 (Nat.zero_le _) x hx) (h' _ le_rfl x hx) (norm_nonneg _) m0
  have t₂ : ((k+1).choose (k+1) : ℝ)*‖iteratedFDeriv ℝ (k+1) f x‖*
      ‖iteratedFDeriv ℝ (k+1-(k+1)) g x‖ ≤ M*m' := by
    rw [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self]
    exact mul_le_mul (h _ le_rfl x hx) (l' 0 (Nat.zero_le _) x hx) (norm_nonneg _) M0
  linarith

/-- The chain rule. -/
theorem Below.comp {U' : Set V₁} {φ : W → V₁} {f : V₁ → V} {A : Set V₁} {D : ℝ} (oU' : IsOpen U')
    (hf : ContDiffOn ℝ ∞ f U') (hφ : ContDiffOn ℝ ∞ φ U) (maps : MapsTo φ U U')
    (mem : MapsTo φ B A) (h : Below k A f M) (hD : 1 ≤ D) (hd : Below k B φ D) :
    Below k B (fun x => f (φ x)) (k.factorial*M*D^k) := by
  intro j hj x hx
  have M0 := h.nonneg (mem hx)
  have e := norm_iteratedFDerivWithin_comp_le hf hφ (n := j) (by exact_mod_cast le_top)
    oU'.uniqueDiffOn oU.uniqueDiffOn maps (hU hx) (C := M) (D := D) (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen _ oU' (maps (hU hx))]
      exact h i (hi.trans hj) _ (mem hx)) (fun i h₁ hi => by
      rw [iteratedFDerivWithin_of_isOpen _ oU (hU hx)]
      exact (hd i (hi.trans hj) x hx).trans (le_self_pow₀ hD (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ oU (hU hx)] at e
  refine e.trans ?_
  have h₁ : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
  have h₂ : D^j ≤ D^k := pow_le_pow_right₀ hD hj
  gcongr
end

/-- A smooth function has bounded derivatives on a compact set. -/
theorem exists_below {K : Set W} (cK : IsCompact K) (oU : IsOpen U) (hU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ∃ M, 1 ≤ M ∧ Below k K f M := by
  have each : ∀ j : ℕ, ∃ M, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
    intro j
    have c : ContinuousOn (fun x => iteratedFDeriv ℝ j f x) U := by
      have := hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
        oU.uniqueDiffOn
      exact this.congr fun x hx => (iteratedFDerivWithin_of_isOpen _ oU hx).symm
    exact cK.exists_bound_of_continuousOn (c.mono hU)
  choose M hM using each
  refine ⟨1+∑ j ∈ Finset.range (k+1), |M j|,by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k+1)) => abs_nonneg (M j)
    linarith,fun j hj x hx => ?_⟩
  have h₁ := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
  have h₂ := (hM j x hx).trans (le_abs_self _)
  linarith

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
