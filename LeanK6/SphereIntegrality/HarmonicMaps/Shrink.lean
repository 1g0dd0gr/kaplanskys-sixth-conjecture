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

public import LeanK6.Rigidity.HarmonicForms.Local
public import LeanK6.Rigidity.HarmonicForms.Solve
public import LeanK6.Rigidity.HarmonicForms.Limit

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Interior estimates without the highest derivatives

The interior estimates with an explicit dependence on the distance to the
boundary, so that the highest derivatives on the right side can be absorbed
(`interior_ball`), and the equation with a positive potential (`solve_potential`). -/
noncomputable section
namespace HarmonicMaps
open Module Metric Set Filter Topology
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

section Absorb
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {a : W → W →L[ℝ] W} {Λ : ℝ}

/-- The interior estimate of order `k+1` with an explicit constant. -/
theorem interior_poly (am : Ample a Λ) (k : ℕ) : ∃ D, 0 ≤ D ∧ ∀ r₀ ε : ℝ, 0 < r₀ → r₀ ≤ 1 → 0 < ε → ε ≤ 1 →
    ∀ A B : Set W, (∀ x ∈ A, closedBall x r₀ ⊆ B) → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (u : W → V),
      ContDiff ℝ ∞ u → ∀ M F s, Below (k+1) B u M → Below k B (lapl a u) F → Below k B u s →
        Below (k+1) A u (ε*(F+M)+D/(r₀*ε)*s) := by
  induction k with
  | zero =>
    set N : ℝ := (finrank ℝ W : ℝ)
    have L0 := am.mild.nonneg
    have N0 : 0 ≤ N := Nat.cast_nonneg _
    let c : ℝ := min (1/4) (1/(6*Λ*N+1))
    have c0 : 0 < c := by positivity
    refine ⟨1+(80*N+8)/c, by positivity, fun r₀ ε h₀ h₁ e₀ e₁ A B AB V _ _ u hu M F s hM hF hs => ?_⟩
    have AB' : A ⊆ B := fun x hx => AB x hx (mem_closedBall_self h₀.le)
    let r := c*(r₀*ε)
    have pr : 0 < r := by positivity
    have p1 : r₀*ε ≤ r₀ := mul_le_of_le_one_right h₀.le e₁
    have p2 : r₀*ε ≤ ε := mul_le_of_le_one_left e₀.le h₁
    have c4 : c ≤ 1/4 := min_le_left _ _
    have r₁ : r ≤ r₀ := (mul_le_of_le_one_left (by positivity) (by linarith)).trans p1
    have r₂ : r ≤ ε/4 := (mul_le_mul c4 p2 (by positivity) (by norm_num)).trans_eq (by ring)
    have r₃ : r ≤ 1/(6*Λ*N+1) := (mul_le_of_le_one_right c0.le (p1.trans h₁)).trans (min_le_right _ _)
    rw [zero_add, ← zero_add 1, below_succ, below_zero]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      have h₂ : 0 ≤ ε*(F+M) := by positivity
      have h₃ : s ≤ (1+(80*N+8)/c)/(r₀*ε)*s := by
        refine le_mul_of_one_le_left s0 ((one_le_div (by positivity)).mpr ((p1.trans h₁).trans ?_))
        exact le_add_of_nonneg_right (by positivity)
      linarith [hs.point (AB' hx)]
    · have sub : closedBall x r ⊆ B := (closedBall_subset_closedBall r₁).trans (AB x hx)
      have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      have small : 6*Λ*finrank ℝ W*r ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at r₃
        change 6*Λ*N*r ≤ 1
        nlinarith
      have g := gradient (am.mild.calm (c := x) (r := r) (subset_univ _) small) pr
        (fun y _ => hu.contDiffAt.of_le (by norm_num)) hu.continuous.continuousOn (fun y hy => hs.point (sub hy))
        (fun y hy => hF.point (sub (ball_subset_closedBall hy)))
      refine g.trans ?_
      have h₁ : 4*r*F ≤ ε*F := mul_le_mul_of_nonneg_right (by linarith) F0
      have h₂ : (80*N+8)*s/r ≤ (1+(80*N+8)/c)/(r₀*ε)*s := by
        have : (80*N+8)*s/r = (80*N+8)/c/(r₀*ε)*s := by simp only [r]; field_simp
        rw [this]
        gcongr
        linarith
      have h₃ : 0 ≤ ε*M := by positivity
      change 4*r*F+(80*N+8)*s/r ≤ _
      linarith
  | succ k ih =>
    obtain ⟨Ma, Ma0, hMa⟩ := am.bdd (k+1)
    set N : ℝ := (finrank ℝ W : ℝ)
    set E := N*(2^k*Ma) with hE
    have E0 : 0 ≤ E := by positivity
    obtain ⟨D, D0, hD⟩ := ih
    refine ⟨1+D*(1+E), by positivity, fun r₀ ε h₀ h₁ e₀ e₁ A B AB V _ _ u hu M F s hM hF hs => ?_⟩
    have AB' : A ⊆ B := fun x hx => AB x hx (mem_closedBall_self h₀.le)
    have p1 : r₀*ε ≤ 1 := mul_le_one₀ h₁ e₀.le e₁
    have eC : D/(r₀*(ε/(1+E))) = D*(1+E)/(r₀*ε) := by field_simp
    have big (s : ℝ) (s0 : 0 ≤ s) : s+D*(1+E)/(r₀*ε)*s ≤ (1+D*(1+E))/(r₀*ε)*s := by
      have : s ≤ 1/(r₀*ε)*s := le_mul_of_one_le_left s0 ((one_le_div (by positivity)).mpr p1)
      rw [add_div, add_mul]; linarith
    have e₂ : ε/(1+E) ≤ ε := div_le_self e₀.le (by linarith)
    rw [below_succ]
    refine ⟨fun x hx => ?_, ?_⟩
    · have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      have h₂ : 0 ≤ ε*(F+M) := by positivity
      have h₃ : 0 ≤ D*(1+E)/(r₀*ε)*s := by positivity
      linarith [hs.point (AB' hx), big s s0]
    · have hM' := (below_succ.mp hM).2
      have hs' := (below_succ.mp hs).2
      have hF' := (below_succ.mp hF).2
      have ou : IsOpen (univ : Set W) := isOpen_univ
      have su := hu.contDiffOn (s := univ)
      have sa := am.smooth.contDiffOn (s := univ)
      have eq : Below k B (lapl a (fderiv ℝ u)) (F+E*M) := by
        have h₃ : Below k B (fun x => ∑ i, mix a u (stdOrthonormalBasis ℝ W i) x)
            (∑ i : Fin (finrank ℝ W), 2^k*M*Ma) :=
          Below.sum ou (subset_univ _) _ (fun i _ => smooth_mix ou sa su _)
            fun i _ => below_mix ou sa su (subset_univ _) ((stdOrthonormalBasis ℝ W).norm_eq_one i).le hM
              (hMa.mono le_rfl (subset_univ _) le_rfl)
        have h₄ := (hF'.sub ou (subset_univ _) (smooth_fderiv ou (smooth_lapl ou sa su))
          (ContDiffOn.sum fun i _ => smooth_mix ou sa su _) h₃).congr ou (subset_univ _)
            (g := lapl a (fderiv ℝ u)) fun x hx => lapl_fderiv ou sa su hx
        intro j hj x hx
        refine (h₄ j hj x hx).trans ?_
        have : ∑ i : Fin (finrank ℝ W), 2^k*M*Ma = E*M := by simp [hE, N]; ring
        linarith
      intro j hj x hx
      have M0 := hM.nonneg (AB' hx)
      have F0 := hF.nonneg (AB' hx)
      have s0 := hs.nonneg (AB' hx)
      refine (hD r₀ (ε/(1+E)) h₀ h₁ (by positivity) (e₂.trans e₁) A B AB (W →L[ℝ] V) (fderiv ℝ u)
        (hu.fderiv_right (by simp)) M (F+E*M) s hM' eq hs' j hj x hx).trans ?_
      rw [eC]
      have h₁ : ε/(1+E)*(F+E*M+M) ≤ ε*(F+M) := by
        have : ε/(1+E)*(F+E*M+M) = ε/(1+E)*F+ε*M := by field_simp; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right e₂ F0
        linarith
      linarith [big s s0]

/-- The derivatives of order `k+1` in a ball are bounded by the lower ones in a larger ball. -/
theorem interior_ball (am : Ample a Λ) (k : ℕ) {R d : ℝ} (R0 : 0 < R) (d0 : 0 < d) (d1 : d ≤ 1) : ∃ C, 0 ≤ C ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (u : W → V), ContDiff ℝ ∞ u → (∃ M, Below (k+1) univ u M) →
      ∀ F s, Below k (ball 0 (R+d)) (lapl a u) F → Below k (ball 0 (R+d)) u s → Below (k+1) (ball 0 R) u (F+C*s) := by
  obtain ⟨D, D0, hD⟩ := interior_poly am k
  refine ⟨16*D/d, by positivity, fun V _ _ u hu ⟨M, hM⟩ F s hF hs => ?_⟩
  let ρ (j : ℕ) : ℝ := R+d*(1-(1/2)^j)
  have ρ1 (j) : ρ j ≤ R+d := by
    have : d*(1-(1/2)^j) ≤ d*1 := mul_le_mul_of_nonneg_left (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1/2) j]) d0.le
    simp only [ρ]; linarith
  have m0 : (0 : W) ∈ ball (0 : W) (R+d) := mem_ball_self (by positivity)
  have F0 := hF.nonneg m0
  have s0 := hs.nonneg m0
  have M0 := hM.nonneg (mem_univ 0)
  have step (m : ℕ) : ∀ j, Below (k+1) (ball 0 (ρ j)) u (F+16*D/d*2^j*s+(1/4)^m*M) := by
    induction m with
    | zero =>
      intro j
      refine hM.mono le_rfl (subset_univ _) ?_
      have : 0 ≤ 16*D/d*2^j*s := by positivity
      rw [pow_zero]; linarith
    | succ m ih =>
      intro j
      let r₀ := d*(1/2)^(j+1)
      have r0 : 0 < r₀ := by positivity
      have r1 : r₀ ≤ 1 := mul_le_one₀ d1 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have sub := ball_subset_ball (x := (0 : W)) (ρ1 (j+1))
      refine (hD r₀ (1/4) r0 r1 (by norm_num) (by norm_num) (ball 0 (ρ j)) (ball 0 (ρ (j+1))) (fun x hx y hy => ?_) V u hu _ F s
        (ih (j+1)) (hF.mono le_rfl sub le_rfl) (hs.mono le_rfl sub le_rfl)).mono le_rfl subset_rfl ?_
      · rw [mem_ball_zero_iff] at hx ⊢
        rw [mem_closedBall_iff_norm] at hy
        have a := norm_add_le x (y-x)
        rw [add_sub_cancel] at a
        have : ρ (j+1) = ρ j+r₀ := by simp only [ρ, r₀, pow_succ]; ring
        linarith
      · have e₁ : D/(r₀*(1/4)) = 8*D/d*2^j := by
          have : (1/2 : ℝ)^(j+1) = (2^j)⁻¹/2 := by rw [pow_succ, one_div, inv_pow]; ring
          simp only [r₀, this]; field_simp; ring
        rw [e₁]
        have e₂ : 1/4*(F+(F+16*D/d*2^(j+1)*s+(1/4)^m*M))+8*D/d*2^j*s = F/2+16*D/d*2^j*s+(1/4)^(m+1)*M := by
          rw [pow_succ, pow_succ]; ring
        rw [e₂]; linarith
  intro j hj x hx
  have lim : Tendsto (fun m : ℕ => F+16*D/d*2^0*s+(1/4)^m*M) atTop (𝓝 (F+16*D/d*2^0*s+0*M)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M).const_add _
  have h := ge_of_tendsto' lim fun m => step m 0 j hj x (by simpa [ρ] using hx)
  simpa using h
end Absorb
end HarmonicMaps
