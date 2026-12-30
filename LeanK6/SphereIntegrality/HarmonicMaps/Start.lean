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

public import LeanK6.SphereIntegrality.HarmonicMaps.Mix

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # An equivariant Lipschitz map -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff

variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (N : Net Γ X W)
  {Y : Type} [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]

/-- The weight of an element of the group at a point. -/
def wgt (i : N.ι) (g : Γ) (x : X) : ℝ := N.ext i (fun x => amp N i x^2) (g⁻¹ • x)

variable {N}

theorem wgt_nonneg (i : N.ι) (g : Γ) (x : X) : 0 ≤ wgt N i g x := by
  by_cases h : ∃ z ∈ ball (0 : W) 4, N.c i z = g⁻¹ • x
  · obtain ⟨z, hz, e⟩ := h
    rw [wgt, ← e, ext_at i _ hz]; exact (N.chart i).total_nonneg (fun _ => sq_nonneg _) _
  · push Not at h
    rw [wgt, ext_none i _ h]

theorem wgt_sum {x : X} {T : N.ι → Finset Γ} (hT : ∀ i, Hit N i x ⊆ T i) (f : Γ → ℝ) : ∑ i, ∑ g ∈ T i, wgt N i g x*f g = ∑ i, ∑ᶠ g : Γ, wgt N i g x*f g :=
  Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ fun g hg => by
    by_contra no
    exact hg (by simp only [wgt]; rw [ext_hit fun h => no (hT i h), zero_mul])).symm

/-- The elements of the group which are seen at a point. -/
def hits (i : N.ι) (x : X) : Finset Γ := (hit_finite (N := N) i x).toFinset

theorem hits_sub (i : N.ι) (x : X) : Hit N i x ⊆ hits (N := N) i x := (Set.Finite.coe_toFinset _).ge

/-- The average of the orbit of a point. -/
def orb (y₀ : Y) (x : X) : Avg Y where
  L f := ∑ i, ∑ g ∈ hits (N := N) i x, wgt N i g x*f (g • y₀)
  B := ⋃ i, (fun g : Γ => g • y₀) '' (hits (N := N) i x)
  bdd := (Set.finite_iUnion fun i => (hits i x).finite_toSet.image _).isBounded
  add f g _ _ := by simp only [mul_add, Finset.sum_add_distrib]
  mul c f _ := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
  mono f f' _ _ le := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g hg =>
    mul_le_mul_of_nonneg_left (le _ (mem_iUnion.mpr ⟨i, g, hg, rfl⟩)) (wgt_nonneg i g x)
  one := by
    rw [wgt_sum (fun i => hits_sub i x) fun _ => 1]
    simp only [mul_one]
    exact amp_sum N x

theorem orb_eq (y₀ : Y) {x : X} {T : N.ι → Finset Γ} (hT : ∀ i, Hit N i x ⊆ T i) (f : Y → ℝ) :
    (orb (N := N) y₀ x).L f = ∑ i, ∑ g ∈ T i, wgt N i g x*f (g • y₀) :=
  (wgt_sum (fun i => hits_sub i x) fun g => f (g • y₀)).trans (wgt_sum hT fun g => f (g • y₀)).symm

theorem orb_move (y₀ : Y) (g₀ : Γ) (x : X) (f : Y → ℝ) : (orb (N := N) y₀ (g₀ • x)).L f = (orb (N := N) y₀ x).L fun y => f (g₀ • y) := by
  refine (wgt_sum (fun i => hits_sub i (g₀ • x)) fun g => f (g • y₀)).trans (Eq.trans ?_ (wgt_sum (fun i => hits_sub i x) fun g => f (g₀ • g • y₀)).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_comp_equiv (Equiv.mulLeft g₀)]
  refine finsum_congr fun g => ?_
  change N.ext i _ ((g₀*g)⁻¹ • g₀ • x)*f ((g₀*g) • y₀) = N.ext i _ (g⁻¹ • x)*_
  rw [mul_inv_rev, mul_smul, inv_smul_smul, mul_smul]

/-- The weights are smooth in the charts. -/
theorem wgt_smooth (i j : N.ι) (g : Γ) : ContDiffOn ℝ ∞ (fun z => wgt N i g (N.c j z)) (ball 0 4) :=
  piece_smooth ⟨(amp_smooth N i).pow 2, fun x hx => by simp only [amp_off N i hx]; norm_num⟩

variable (N) in
/-- An equivariant map with values in a closed convex invariant set, Lipschitz in the charts. -/
theorem exists_start (y₀ : Y) {D : Set Y} (cD : IsClosed D) (hD : Conv D) (mD : ∀ g : Γ, g • y₀ ∈ D) :
    ∃ u₀ : X → Y, Cts N u₀ ∧ (∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) ∧ (∀ x, u₀ x ∈ D) ∧
      ∃ Λ : ℝ, ∀ i, ∀ z ∈ closedBall (0 : W) 3, ∀ z' ∈ closedBall (0 : W) 3, dist (u₀ (N.c i z)) (u₀ (N.c i z')) ≤ Λ*‖z-z'‖ := by
  choose u₀ hu using fun x => (orb (N := N) y₀ x).exists_bar
  have eq (g : Γ) (x : X) : u₀ (g • x) = g • u₀ x := by
    refine Avg.IsBar.unique (hu (g • x)) fun a => ?_
    have d (a b : Y) : dist a (g • b) = dist (g⁻¹ • a) b := by rw [← dist_smul g⁻¹ a (g • b), inv_smul_smul]
    rw [orb_move, orb_move]
    simp only [d, inv_smul_smul]
    exact hu x _
  -- the Lipschitz estimate
  have lip (j : N.ι) {R : ℝ} (hR : R < 4) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ z ∈ closedBall (0 : W) R, ∀ z' ∈ closedBall (0 : W) R,
      dist (u₀ (N.c j z)) (u₀ (N.c j z')) ≤ Λ*‖z-z'‖ := by
    have sub : closedBall (0 : W) R ⊆ ball 0 4 := closedBall_subset_ball hR
    let T (i : N.ι) : Finset Γ := (N.finite i j).toFinset
    have hT {z : W} (hz : z ∈ ball (0 : W) 4) (i : N.ι) : Hit N i (N.c j z) ⊆ T i := by
      rintro g ⟨x, hx, e⟩
      exact (N.finite i j).mem_toFinset.mpr ⟨x, hx, z, hz, e⟩
    have l (i : N.ι) (g : Γ) : ∃ C : NNReal, LipschitzOnWith C (fun z => wgt N i g (N.c j z)) (closedBall 0 R) :=
      ((wgt_smooth i j g).mono sub |>.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)
    choose C hC using l
    let M : ℝ := ∑ i, ∑ g ∈ T i, dist (g • y₀) y₀
    have M0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => dist_nonneg
    have hM (i : N.ι) (g : Γ) (hg : g ∈ T i) : dist (g • y₀) y₀ ≤ M :=
      (Finset.single_le_sum (f := fun g => dist (g • y₀) y₀) (fun g _ => dist_nonneg) hg).trans
        (Finset.single_le_sum (f := fun i => ∑ g ∈ T i, dist (g • y₀) y₀) (fun i _ => Finset.sum_nonneg fun g _ => dist_nonneg) (Finset.mem_univ i))
    have near {z : W} (hz : z ∈ closedBall (0 : W) R) : dist (u₀ (N.c j z)) y₀ ≤ M := by
      have v := (hu (N.c j z)).var y₀
      have p : 0 ≤ (orb (N := N) y₀ (N.c j z)).L fun y => dist (u₀ (N.c j z)) y^2 := Avg.ge_of _ (by fun_prop) fun y _ => sq_nonneg _
      have q : (orb (N := N) y₀ (N.c j z)).L (fun y => dist y₀ y^2) ≤ M^2 := by
        refine Avg.le_of _ (by fun_prop) fun y hy => ?_
        obtain ⟨i, g, hg, rfl⟩ := mem_iUnion.mp hy
        refine pow_le_pow_left₀ dist_nonneg ?_ 2
        rw [dist_comm]
        exact hM i g (hT (sub hz) i ((hit_finite i _).mem_toFinset.mp hg))
      exact abs_le_of_sq_le_sq' (by linarith) M0 |>.2
    refine ⟨2*M*∑ i, ∑ g ∈ T i, (C i g : ℝ), by positivity, fun z hz z' hz' => ?_⟩
    set a := u₀ (N.c j z)
    set a' := u₀ (N.c j z')
    have v₁ := (hu (N.c j z)).var a'
    have v₂ := (hu (N.c j z')).var a
    rw [orb_eq y₀ (hT (sub hz)), orb_eq y₀ (hT (sub hz))] at v₁
    rw [orb_eq y₀ (hT (sub hz')), orb_eq y₀ (hT (sub hz')), dist_comm a' a] at v₂
    change dist a a'^2+_ ≤ _ at v₁
    have term (i : N.ι) (g : Γ) (hg : g ∈ T i) : (wgt N i g (N.c j z)-wgt N i g (N.c j z'))*(dist a' (g • y₀)^2-dist a (g • y₀)^2) ≤
        C i g*‖z-z'‖*(dist a a'*(4*M)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have b₁ := (hC i g).dist_le_mul z hz z' hz'
      rw [Real.dist_eq, dist_eq_norm] at b₁
      refine mul_le_mul b₁ ?_ (abs_nonneg _) (by positivity)
      have e : dist a' (g • y₀)^2-dist a (g • y₀)^2 = (dist a' (g • y₀)-dist a (g • y₀))*(dist a' (g • y₀)+dist a (g • y₀)) := by ring
      rw [e, abs_mul]
      have b₂ : |dist a' (g • y₀)-dist a (g • y₀)| ≤ dist a a' := by rw [dist_comm a a']; exact abs_dist_sub_le _ _ _
      have b₃ : |dist a' (g • y₀)+dist a (g • y₀)| ≤ 4*M := by
        rw [abs_of_nonneg (by positivity)]
        have k := hM i g hg
        rw [dist_comm] at k
        linarith [dist_triangle a' y₀ (g • y₀), dist_triangle a y₀ (g • y₀), near hz, near hz']
      exact mul_le_mul b₂ b₃ (abs_nonneg _) dist_nonneg
    have tot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun g (hg : g ∈ T i) => term i g hg
    simp only [← Finset.sum_mul] at tot
    have ex : ∑ i, ∑ g ∈ T i, (wgt N i g (N.c j z)-wgt N i g (N.c j z'))*(dist a' (g • y₀)^2-dist a (g • y₀)^2) =
        (∑ i, ∑ g ∈ T i, wgt N i g (N.c j z)*dist a' (g • y₀)^2)-(∑ i, ∑ g ∈ T i, wgt N i g (N.c j z)*dist a (g • y₀)^2)-
          ((∑ i, ∑ g ∈ T i, wgt N i g (N.c j z')*dist a' (g • y₀)^2)-∑ i, ∑ g ∈ T i, wgt N i g (N.c j z')*dist a (g • y₀)^2) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
    rw [ex] at tot
    have fin : dist a a'*dist a a' ≤ dist a a'*(2*M*(∑ i, ∑ g ∈ T i, (C i g : ℝ))*‖z-z'‖) := by nlinarith
    rcases (dist_nonneg (x := a) (y := a')).eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_left fin h
  refine ⟨u₀, fun i g z hz => ?_, eq, fun x => (hu x).mem cD hD ?_, ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    rw [mem_ball_zero_iff] at hz
    obtain ⟨R, h₁, h₂⟩ := exists_between hz
    obtain ⟨Λ, Λ0, hΛ⟩ := lip i h₂
    have c : ContinuousOn (fun z => u₀ (N.c i z)) (closedBall 0 R) :=
      (LipschitzOnWith.of_dist_le_mul (K := ⟨Λ, Λ0⟩) fun z hz z' hz' => by rw [dist_eq_norm z]; exact hΛ z hz z' hz').continuousOn
    simp only [eq]
    exact (isometry_smul Y g).continuous.continuousAt.comp (c.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h₁)) ball_subset_closedBall))
  · intro y hy
    obtain ⟨i, g, -, rfl⟩ := mem_iUnion.mp hy
    exact mD g
  · choose Λ Λ0 hΛ using fun i => lip i (R := 3) (by norm_num)
    refine ⟨∑ i, Λ i, fun i z hz z' hz' => (hΛ i z hz z' hz').trans ?_⟩
    gcongr
    exact Finset.single_le_sum (fun i _ => Λ0 i) (Finset.mem_univ i)
end HarmonicMaps
