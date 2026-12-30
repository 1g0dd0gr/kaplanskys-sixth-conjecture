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

public import LeanK6.SphereIntegrality.HarmonicMaps.Lift
public import LeanK6.SphereIntegrality.HarmonicMaps.Vary
public import LeanK6.SphereIntegrality.HarmonicMaps.Zoom

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # From the tangent map to the map

If the tangent map of a harmonic map at a vertex is split with a line, then
the lifted direct sum splits the map near the vertex (`split_near`): at a small
scale the hypotheses of the splitting theorem hold at all centres. -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum MeasureTheory Filter Topology Metric

section Values
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}

theorem val_cont (v : W) : Continuous fun x : Bld K W n => x.val v := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have d : Tendsto (fun x : Bld K W n => dist x y) (𝓝 y) (𝓝 0) := by
    have := (continuous_id.dist continuous_const : Continuous fun x : Bld K W n => dist x y).tendsto y
    simpa using this
  have up : Tendsto (fun x : Bld K W n => Real.exp (dist x y)*y.val v) (𝓝 y) (𝓝 (y.val v)) := by
    have := ((Real.continuous_exp.tendsto 0).comp d).mul_const (y.val v)
    simpa using this
  have low : Tendsto (fun x : Bld K W n => Real.exp (-dist x y)*y.val v) (𝓝 y) (𝓝 (y.val v)) := by
    have := ((Real.continuous_exp.tendsto (-0)).comp d.neg).mul_const (y.val v)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low up (fun x => ?_) fun x => Bld.val_le x y v
  have := Bld.val_le y x v
  rw [dist_comm] at this
  simp only
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact this

theorem lvol_lip (β : Basis (Fin n) K W) (x y : Bld K W n) : |lvol β x.val-lvol β y.val| ≤ n*dist x y := by
  obtain ⟨b, u, v, rfl, rfl⟩ := Bld.exists_common x y
  change |lvol β (wnorm b u)-lvol β (wnorm b v)| ≤ _
  rw [lvol_eq, lvol_eq, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |u i-v i| ≤ ∑ _i : Fin n, dist (Bld.pt b u) (Bld.pt b v) := sum_le_sum fun i _ => by
        rw [Bld.dist_pt, abs_sub_comm]
        exact Real.abs_le_sqrt (single_le_sum (f := fun i => (v i-u i)^2) (fun i _ => sq_nonneg _) (mem_univ i))
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem lvol_cont (β : Basis (Fin n) K W) : Continuous fun x : Bld K W n => lvol β x.val :=
  (LipschitzWith.of_dist_le_mul (K := n) fun x y => by rw [Real.dist_eq]; exact_mod_cast lvol_lip β x y).continuous

/-- Bases of the same lattice give the same volumes. -/
theorem lvol_same {J : Type} [Fintype J] [DecidableEq J] {β₀ : Basis (Fin n) K W} {β : Basis J K W}
    (h : wnorm β₀ 0 = wnorm β 0) (x : Bld K W n) : lvol β x.val = lvol β₀ x.val := by
  obtain ⟨C, hC⟩ := lvol_change β₀ β
  have a := hC (Bld.pt β₀ 0)
  have e₁ : lvol β₀ (Bld.pt β₀ 0).val = 0 := by
    change lvol β₀ (wnorm β₀ 0) = 0
    rw [lvol_eq, Basis.det_self, norm_one, Real.log_one]; simp
  have e₂ : lvol β (Bld.pt β₀ 0).val = 0 := by
    change lvol β (wnorm β₀ 0) = 0
    rw [h, lvol_eq, Basis.det_self, norm_one, Real.log_one]; simp
  rw [e₁, e₂] at a
  linarith [hC x]

theorem sigma_pair {J : Type} [Fintype J] (σ : J ≃ Fin n) (x y : Bld K W n) :
    ∃ (B : Basis J K W) (u u' : J → ℝ), x.val = wnorm B u ∧ y.val = wnorm B u' ∧ ∑ i, (u' i-u i)^2 = dist x y^2 := by
  obtain ⟨b, u, v, rfl, rfl⟩ := Bld.exists_common x y
  have r (u : Fin n → ℝ) : wnorm b u = wnorm (b.reindex σ.symm) (u ∘ σ) := by
    funext w
    simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply, Equiv.symm_symm]
    exact (σ.iSup_comp (g := fun i => ‖b.repr w i‖*Real.exp (u i))).symm
  refine ⟨_, _, _, r u, r v, ?_⟩
  rw [Bld.dist_pt, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact σ.sum_comp fun i => (v i-u i)^2
end Values

section Trivial
variable {k : Type} [NormedField k] [IsUltrametricDist k] (triv : ∀ a : k, a ≠ 0 → ‖a‖ = 1) {W : Type}
  [AddCommGroup W] [Module k W] {n : ℕ}
include triv

theorem triv_same {J : Type} [Fintype J] [DecidableEq J] (β₀ : Basis (Fin n) k W) (β : Basis J k W) :
    wnorm β₀ 0 = wnorm β 0 := by
  have one {J : Type} [Fintype J] (β : Basis J k W) {v : W} (hv : v ≠ 0) : wnorm β 0 v = 1 := by
    have ne : Nonempty J := by
      by_contra no
      rw [not_nonempty_iff] at no
      exact hv (β.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => no.elim i))
    obtain ⟨i, hi⟩ := exists_coord β 0 v
    have p := wnorm_pos β 0 hv
    rw [Pi.zero_apply, Real.exp_zero, mul_one] at hi
    rw [hi] at p ⊢
    exact triv _ (norm_pos_iff.mp p)
  funext v
  by_cases hv : v = 0
  · rw [hv, wnorm_zero, wnorm_zero]
  · rw [one β₀ hv, one β hv]

theorem lvol_dilate {c : ℝ} (c0 : 0 ≤ c) (β : Basis (Fin n) k W) (x : Bld k W n) :
    lvol β (Bld.dilate c x).val = c*lvol β x.val := by
  obtain ⟨b, u, rfl⟩ := Bld.exists_pt x
  rw [Bld.dilate_pt triv c0]
  change lvol β (wnorm b _) = c*lvol β (wnorm b u)
  rw [lvol_eq, lvol_eq, triv _ (det_ne β b), Real.log_one, ← mul_sum]; ring
end Trivial

theorem Residue.map_lvol {K k : Type} [NormedField K] [NormedField k] [IsUltrametricDist K] [IsUltrametricDist k]
    (r : Residue K k) {W : Type} [AddCommGroup W] [Module K W] {n : ℕ} (b₀ : Basis (Fin n) K W) (e : Basis (Fin n) k (Fin n → k))
    {x : Bld K W n} (hx : dist x (Bld.pt b₀ 0) ≤ r.ε) : lvol e (r.map b₀ x).val = lvol b₀ x.val := by
  obtain ⟨F, u, w, h, rfl, -, hu, -⟩ := r.uni_common b₀ hx hx
  rw [r.map_pt b₀ h hu, ← lvol_same h]
  change lvol e (wnorm _ u) = lvol F (wnorm F u)
  rw [lvol_eq, lvol_eq, r.triv _ (det_ne _ _), Basis.det_self, norm_one]

section Operators
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inverses of operators near the identity. -/
theorem inverses {σ : E → E →L[ℝ] E} {A : ℝ} (cσ : Continuous σ) (near : ∀ x, ‖σ x-1‖ ≤ 1/4)
    (lip : ∀ x x', ‖σ x-σ x'‖ ≤ A*‖x-x'‖) :
    ∃ T : E → E →L[ℝ] E, Continuous T ∧ (∀ x y, T x (σ x y) = y) ∧ (∀ x y, σ x (T x y) = y) ∧ (∀ x, ‖σ x‖ ≤ 2) ∧
      (∀ x, ‖T x‖ ≤ 2) ∧ ∀ x x', ‖T x-T x'‖ ≤ 4*A*‖x-x'‖ := by
  rcases subsingleton_or_nontrivial E with em | nt
  · refine ⟨σ, cσ, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _, fun x => ?_, fun x => ?_, fun x x' => ?_⟩
    · rw [Subsingleton.elim (σ x) 0, norm_zero]; norm_num
    · rw [Subsingleton.elim (σ x) 0, norm_zero]; norm_num
    · rw [Subsingleton.elim (σ x) (σ x'), sub_self, norm_zero, Subsingleton.elim x x', sub_self, norm_zero, mul_zero]
  have un (x) : IsUnit (σ x) := by
    have : ‖1-σ x‖ < 1 := by rw [norm_sub_rev]; linarith [near x]
    have := isUnit_one_sub_of_norm_lt_one this
    rwa [sub_sub_cancel] at this
  let T (x : E) : E →L[ℝ] E := Ring.inverse (σ x)
  have h₁ (x) : T x*σ x = 1 := Ring.inverse_mul_cancel _ (un x)
  have h₂ (x) : σ x*T x = 1 := Ring.mul_inverse_cancel _ (un x)
  have nT (x) : ‖T x‖ ≤ 2 := by
    have e : T x = 1-T x*(σ x-1) := by rw [mul_sub, h₁, mul_one]; abel
    have a : ‖T x‖ ≤ 1+‖T x‖*(1/4) := by
      conv_lhs => rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (near x) (norm_nonneg _))))
      exact ContinuousLinearMap.norm_id_le
    linarith
  have lT (x x') : ‖T x-T x'‖ ≤ 4*A*‖x-x'‖ := by
    have e : T x-T x' = T x*(σ x'-σ x)*T x' := by
      rw [mul_sub, sub_mul, mul_assoc, h₂, mul_one, h₁, one_mul]
    rw [e]
    have a := lip x' x
    rw [norm_sub_rev x' x] at a
    have p : 0 ≤ A*‖x-x'‖ := (norm_nonneg _).trans a
    calc ‖T x*(σ x'-σ x)*T x'‖ ≤ ‖T x‖*‖σ x'-σ x‖*‖T x'‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2*(A*‖x-x'‖)*2 := mul_le_mul (mul_le_mul (nT x) a (norm_nonneg _) (by norm_num)) (nT x') (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have B0 : 0 ≤ |A| := abs_nonneg A
  have cT : Continuous T := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (4*|A|)) fun x x' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact (lT x x').trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (norm_nonneg _))).continuous
  refine ⟨T, cT, fun x y => ?_, fun x y => ?_, fun x => ?_, nT, lT⟩
  · exact congrArg (fun f : E →L[ℝ] E => f y) (h₁ x)
  · exact congrArg (fun f : E →L[ℝ] E => f y) (h₂ x)
  · have := norm_add_le (σ x-1) 1
    rw [sub_add_cancel] at this
    have n1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [near x]
end Operators

section Near
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] {η : Type} [Fintype η] (o : OrthonormalBasis η ℝ E)
  {K k : Type} [NormedField K] [NormedField k] [IsUltrametricDist K] [IsUltrametricDist k] [ProperSpace K] [ProperSpace k]
  (r : Residue K k) {W : Type} [AddCommGroup W] [Module K W] {n : ℕ} (b₀ : Basis (Fin n) K W)

/-- Being a subsolution only depends on the operator on the set. -/
theorem WeakSub.congr_op {σ σ' : E → E →L[ℝ] E} {w w' : E → ℝ} {U : Set E} {f : E → ℝ} (h : WeakSub μ o σ w U f)
    (e : ∀ x ∈ U, σ x = σ' x) (e' : ∀ x ∈ U, w x = w' x) : WeakSub μ o σ' w' U f := fun ψ s c t p => by
  refine (h ψ s c t p).trans_eq (integral_congr_ae (.of_forall fun z => ?_))
  by_cases hz : z ∈ tsupport ψ
  · simp only [e z (t hz), e' z (t hz)]
  · simp only [hess_zero hz, _root_.zero_apply, Finset.sum_const_zero, zero_mul, mul_zero]

theorem test_const {Y : Type*} [MetricSpace Y] [Hadamard Y] (a : ℝ) : Test fun _ : Y => a :=
  ⟨fun _ _ => by simp, 0, fun _ _ => by simp⟩

theorem test_vol {F : Submodule K W} {j : ℕ} (β : Basis (Fin j) K F) : Test (Bld.vol (n := n) β) :=
  ⟨Bld.vol_conv β, j, Bld.vol_lip β⟩

theorem test_sum {Y ι : Type*} [MetricSpace Y] [Hadamard Y] [Fintype ι] {F : ι → Y → ℝ} (h : ∀ a, Test (F a)) :
    Test fun y => ∑ a, F a y := by
  choose c B hB using h
  refine ⟨fun x y => ?_, ∑ a, B a, fun x y => ?_⟩
  · rw [← sum_add_distrib, sum_div]
    exact sum_le_sum fun a _ => c a x y
  · rw [← sum_sub_distrib, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hB a x y)

variable {σ : E → E →L[ℝ] E} {w : E → ℝ} {R : ℝ} {u : E → Bld K W n}

/-- The mean value inequality at a small scale, for all centres near the point. -/
theorem scaled_mean (geo : Geo μ o σ w R) (h : HMap μ o σ w R u) :
    ∃ (T : E → E →L[ℝ] E) (C ρ₀ : ℝ), Continuous T ∧ (∀ x, Near1 (T x)) ∧ 0 ≤ C ∧ 0 < ρ₀ ∧ ρ₀ < R ∧
      (∀ x x', ‖T x-T x'‖ ≤ C*‖x-x'‖) ∧
      ∀ F : Bld K W n → ℝ, Test F → ∀ (s B : ℝ) (p x : E) (t : ℝ), 0 < s → C*s ≤ 1 → 2*s ≤ ρ₀ → 0 ≤ B → ‖p‖ ≤ 1 → 0 < t → ‖x‖+t ≤ 1 →
        (∀ z, ‖z‖ ≤ 1 → |F (u (s • (p+z)))-F (u (s • (p+x)))| ≤ B*‖z-x‖) →
          F (u (s • (p+x))) ≤ mean μ (ker μ (T (s • (p+x)))) t (fun z => F (u (s • (p+z)))) x+C*B*s*t^2 := by
  obtain ⟨A, A0, hσ, hw⟩ := geo.lip
  let ρ₀ := min (R/2) (1/(4*(A+1)))
  have ρ0 : 0 < ρ₀ := lt_min (by linarith [geo.pos]) (by positivity)
  have ρR : ρ₀ < R := (min_le_left _ _).trans_lt (by linarith [geo.pos])
  have ρA : A*ρ₀ ≤ 1/4 := by
    calc A*ρ₀ ≤ (A+1)*(1/(4*(A+1))) := mul_le_mul (by linarith) (min_le_right _ _) ρ0.le (by positivity)
      _ = 1/4 := by field_simp
  have inR (x : E) : HMap.retr ρ₀ x ∈ ball (0 : E) R := mem_ball_zero_iff.mpr ((HMap.retr_norm ρ0 x).trans_lt ρR)
  have m0 : (0 : E) ∈ ball (0 : E) R := mem_ball_self geo.pos
  have cr : Continuous (HMap.retr ρ₀ : E → E) := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact HMap.retr_lip ρ0 x y).continuous
  let σ' (x : E) := σ (HMap.retr ρ₀ x)
  let w' (x : E) := w (HMap.retr ρ₀ x)
  have small (x : E) : A*‖HMap.retr ρ₀ x‖ ≤ 1/4 := (mul_le_mul_of_nonneg_left (HMap.retr_norm ρ0 x) A0).trans ρA
  have near (x) : ‖σ' x-1‖ ≤ 1/4 := by
    have := hσ _ (inR x) 0 m0
    rw [geo.oneσ, sub_zero] at this
    exact this.trans (small x)
  have wn (x) : |w' x-1| ≤ 1/4 := by
    have := hw _ (inR x) 0 m0
    rw [geo.onew, sub_zero] at this
    exact this.trans (small x)
  have lσ (x x') : ‖σ' x-σ' x'‖ ≤ 2*A*‖x-x'‖ := (hσ _ (inR x) _ (inR x')).trans (by
    rw [mul_comm 2 A, mul_assoc]; exact mul_le_mul_of_nonneg_left (HMap.retr_lip ρ0 x x') A0)
  have lw (x x') : |w' x-w' x'| ≤ 2*A*‖x-x'‖ := (hw _ (inR x) _ (inR x')).trans (by
    rw [mul_comm 2 A, mul_assoc]; exact mul_le_mul_of_nonneg_left (HMap.retr_lip ρ0 x x') A0)
  obtain ⟨T, cT, h₁, h₂, nσ, nT, lT⟩ := inverses (geo.cσ.comp cr) near lσ
  obtain ⟨C, C0, mv⟩ := sub_mean μ o
  refine ⟨T, max (4*(2*A)) (C*(4*A)), ρ₀, cT, fun x => ⟨σ' x, h₁ x, h₂ x, nσ x, nT x⟩, le_max_of_le_left (by positivity),
    ρ0, ρR, fun x x' => (lT x x').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), ?_⟩
  intro F hF s B p x t s0 sC sρ B0 hp t0 ht lipF
  obtain ⟨conv, L, hL⟩ := id hF
  have cF : Continuous F := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y => by
    rw [Real.dist_eq]
    exact (hL x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)).continuous
  have in₁ {z : E} (hz : ‖z‖ ≤ 1) : ‖s • (p+z)‖ ≤ ρ₀ := by
    rw [norm_smul, Real.norm_of_nonneg s0.le]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le p z).trans (add_le_add hp hz)) s0.le).trans ?_
    linarith
  have ball₁ {z : E} (hz : z ∈ closedBall x t) : ‖z‖ ≤ 1 := by
    rw [mem_closedBall_iff_norm] at hz
    have := norm_add_le x (z-x)
    rw [add_sub_cancel] at this
    linarith
  have H := h.affine μ o (s • p) (R' := 1) s0 fun z hz => by
    rw [← smul_add, mem_ball_zero_iff]
    exact (in₁ (mem_ball_zero_iff.mp hz).le).trans_lt ρR
  simp only [← smul_add] at H
  -- the open ball can be replaced by the closed ball in it
  have H' := h.affine μ o (s • p) (R' := R/s-1) s0 fun z hz => by
    rw [← smul_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg s0.le]
    rw [mem_ball_zero_iff] at hz
    calc s*‖p+z‖ < s*(R/s) := mul_lt_mul_of_pos_left ((norm_add_le _ _).trans_lt (by linarith)) s0
      _ = R := mul_div_cancel₀ _ s0.ne'
  simp only [← smul_add] at H'
  have big : 1 < R/s-1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ s0]; linarith
  have sb : closedBall x t ⊆ ball (0 : E) (R/s-1) := fun z hz => mem_ball_zero_iff.mpr ((ball₁ hz).trans_lt big)
  have ws {G : Bld K W n → ℝ} (hG : Test G) : WeakSub μ o (fun z => σ' (s • (p+z))) (fun z => w' (s • (p+z)))
      (closedBall x t) fun z => G (u (s • (p+z))) :=
    ((H'.sub G hG).mono μ o sb).congr_op μ o (fun z hz => by simp only [σ', HMap.retr_in ρ0 (in₁ (ball₁ hz))])
      fun z hz => by simp only [w', HMap.retr_in ρ0 (in₁ (ball₁ hz))]
  have dz (z : E) : ‖s • (p+z)-s • (p+x)‖ = s*‖z-x‖ := by
    rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg s0.le]
  have w0 : 3/4 ≤ w' (s • (p+x)) := by linarith [(abs_le.mp (wn (s • (p+x)))).1]
  have As : 0 ≤ A*s := by positivity
  have t1 : t ≤ 1 := by linarith [norm_nonneg x]
  have a := mv (fun z => σ' (s • (p+z))) (fun z => w' (s • (p+z))) (fun z => F (u (s • (p+z)))) x (T (s • (p+x))) B (4*A*s) t
    t0 B0 (by positivity) ?_ ((geo.cσ.comp cr).comp (by fun_prop)) ((geo.cw.comp cr).comp (by fun_prop))
    (cF.comp (h.cont.comp (by fun_prop))) (by linarith) (h₁ _) (h₂ _) (nσ _) (fun z _ => ?_) (fun z _ => ?_)
    (fun z hz => lipF z (ball₁ (mem_closedBall_iff_norm.mpr hz))) (fun c => ws (test_const c)) (ws hF)
  · refine a.trans (add_le_add_right ?_ _)
    have : C*(4*A)*(B*s*t^2) ≤ max (4*(2*A)) (C*(4*A))*(B*s*t^2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have : 4*(2*A)*s ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) s0.le).trans sC
    nlinarith
  · have e : (T (s • (p+x))).comp (σ' (s • (p+z)))-1 = (T (s • (p+x))).comp (σ' (s • (p+z))-σ' (s • (p+x))) := by
      ext v
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      exact congrArg (fun q => T (s • (p+x)) (σ' (s • (p+z)) v)-q) (h₁ (s • (p+x)) v).symm
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (nT _) (lσ _ _) (norm_nonneg _) (by norm_num)).trans_eq ?_
    rw [dz]; ring
  · have wp : 0 < w' (s • (p+x)) := by linarith
    have e : w' (s • (p+z))/w' (s • (p+x))-1 = (w' (s • (p+z))-w' (s • (p+x)))/w' (s • (p+x)) := by field_simp
    rw [e, abs_div, abs_of_pos wp, div_le_iff₀ wp]
    refine (lw _ _).trans ?_
    rw [dz]
    have : 0 ≤ A*s*‖z-x‖ := by positivity
    nlinarith
end Near

end HarmonicMaps
