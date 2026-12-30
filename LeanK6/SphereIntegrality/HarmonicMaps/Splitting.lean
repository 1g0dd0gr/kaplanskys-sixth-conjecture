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

public import LeanK6.SphereIntegrality.HarmonicMaps.Blocks
public import LeanK6.SphereIntegrality.HarmonicMaps.Slab

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The splitting theorem

A family of norms on a ball which moves along the lines in the direction `e` almost as
a geodesic with the weights `z a` on the blocks `V a`, and whose speed is almost the
smallest possible one, is split at the centre by a basis adapted to the blocks. At
points of order one, this splitting supplies the regularity property of the
family of norms used in the argument.
-/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum MeasureTheory

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {W : Type*} [AddCommGroup W] [Module K W]

section Compare
variable {ι : Type*} [Fintype ι]

theorem sum_lt {κ : Type*} (b : Basis ι K W) (u : ι → ℝ) (s : Finset κ) (f : κ → W)
    {c : ℝ} (hc : 0 < c) (h : ∀ k ∈ s, wnorm b u (f k) < c) : wnorm b u (∑ k ∈ s, f k) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [sum_empty, wnorm_zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (wnorm_add_le b u _ _).trans_lt (max_lt (h a (mem_insert_self a s))
      (ih fun k hk => h k (mem_insert_of_mem hk)))

theorem log_shift (b : Basis ι K W) {u u' : ι → ℝ} {c : ℝ} (h : ∀ i, u' i ≤ u i+c) {v : W} (hv : v ≠ 0) :
    Real.log (wnorm b u' v) ≤ Real.log (wnorm b u v)+c := by
  have p := wnorm_pos b u hv
  rw [← Real.log_exp c, ← Real.log_mul p.ne' (Real.exp_ne_zero _)]
  refine Real.log_le_log (wnorm_pos b u' hv) (wnorm_le b u' (by positivity) fun i => ?_)
  calc ‖b.repr v i‖*Real.exp (u' i) ≤ ‖b.repr v i‖*(Real.exp (u i)*Real.exp c) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h i)) (norm_nonneg _)
    _ = ‖b.repr v i‖*Real.exp (u i)*Real.exp c := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (coord_le b u v i) (Real.exp_pos _).le
end Compare

section Blocks
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}

/-- The blocks of two norms are split by one basis. -/
theorem blocks_common (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Σ a, Fin (κ a)) K W)
    (u u' : (Σ a, Fin (κ a)) → ℝ) : ∃ (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w w' : ∀ a, Fin (κ a) → ℝ),
      (∀ a (v : V a), wnorm b u v = wnorm (y a) (w a) v) ∧
        ∀ a (v : V a), wnorm b u' v = wnorm (y a) (w' a) v := by
  obtain ⟨y₁, w₁, h₁⟩ := blocks_split β b u
  obtain ⟨y₂, w₂, h₂⟩ := blocks_split β b u'
  choose y w w' h h' using fun a => common (y₁ a) (y₂ a) (w₁ a) (w₂ a)
  exact ⟨y, w, w', fun a v => (h₁ a v).trans (congrFun (h a) v), fun a v => (h₂ a v).trans (congrFun (h' a) v)⟩

/-- The square of the speed of the model. -/
def speed (κ : ι → ℕ) (z : ι → ℝ) : ℝ := ∑ i : Σ a, Fin (κ a), z i.1^2

def size (κ : ι → ℕ) (z : ι → ℝ) : ℝ := ∑ a, |z a|+∑ i : Σ a, Fin (κ a), |z i.1|

/-- If the volumes of the blocks move as in the model and the speed is not
larger than in the model, then each vector of a block moves as in the model. -/
theorem moved_vol (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Σ a, Fin (κ a)) K W)
    (u u' : (Σ a, Fin (κ a)) → ℝ) (z : ι → ℝ) {l k s : ℝ} (hl : 0 < l) (k0 : 0 ≤ k) (k1 : k ≤ 1) (hs : 0 < s)
    (d : defect hV β (wnorm b u) ≤ l*k*s) (d' : defect hV β (wnorm b u') ≤ l*k*s)
    (vol : ∀ a, |bvol β (wnorm b u') a-bvol β (wnorm b u) a-l*(κ a*z a*s)| ≤ 2*(l*k*s))
    (sp : ∑ i, (u' i-u i)^2 ≤ (l*(Real.sqrt (speed κ z)+k)*s)^2) (a : ι) (v : W) (hv : v ∈ V a) (v0 : v ≠ 0) :
    |Real.log (wnorm b u' v)-Real.log (wnorm b u v)-l*z a*s| ≤
      l*s*(Real.sqrt (k*(2*Real.sqrt (speed κ z)+1+4*size κ z))+k) := by
  obtain ⟨y, w, w', h, h'⟩ := blocks_common β b u u'
  set Q := speed κ z with hQ
  set Z := size κ z with hZ
  have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have Z0 : 0 ≤ Z := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  rw [defect_eq hV β y b u w h] at d
  rw [defect_eq hV β y b u' w' h'] at d'
  let Y := hV.collectedBasis y
  obtain ⟨π, c, m⟩ := matched b Y
  let D := l*k*s
  have D0 : 0 ≤ D := by positivity
  have e₁ (i : Σ a, Fin (κ a)) : Real.log (wnorm b u (Y i)) = w i.1 i.2 := by
    simp only [Y]
    rw [hV.collectedBasis_coe, h, wnorm_basis, Real.log_exp]
  have e₂ (i : Σ a, Fin (κ a)) : Real.log (wnorm b u' (Y i)) = w' i.1 i.2 := by
    simp only [Y]
    rw [hV.collectedBasis_coe, h', wnorm_basis, Real.log_exp]
  let μ (i : Σ a, Fin (κ a)) : ℝ := w' i.1 i.2-w i.1 i.2
  let δ (i : Σ a, Fin (κ a)) : ℝ := u' (π i)-u (π i)
  have one {u : (Σ a, Fin (κ a)) → ℝ} (hd : ∑ i, Real.log (wnorm b u (Y i))-
      (Real.log ‖b.det Y‖+∑ i, u i) ≤ D) (i) : Real.log (wnorm b u (Y i))-(c i+u (π i)) ≤ D :=
    (single_le_sum (f := fun i => Real.log (wnorm b u (Y i))-(c i+u (π i)))
      (fun i _ => sub_nonneg.mpr ((m u).1 i)) (mem_univ i)).trans ((m u).2.trans hd)
  have close (i) : |μ i-δ i| ≤ D := by
    have a₁ := one d i
    have a₂ := one d' i
    have a₃ := (m u).1 i
    have a₄ := (m u').1 i
    rw [e₁] at a₁ a₃
    rw [e₂] at a₂ a₄
    simp only [μ, δ]
    rw [abs_le]
    constructor <;> linarith
  -- the volumes of the blocks in the common bases
  have bv (a) : bvol β (wnorm b u') a-bvol β (wnorm b u) a = ∑ i, μ ⟨a, i⟩ := by
    rw [bvol, bvol, show (fun v : V a => wnorm b u v) = wnorm (y a) (w a) from funext (h a),
      show (fun v : V a => wnorm b u' v) = wnorm (y a) (w' a) from funext (h' a), lvol_eq, lvol_eq,
      sub_sub_sub_cancel_right, ← sum_sub_distrib]
  have low : l*s*Q-2*D*Z ≤ ∑ i, z i.1*δ i := by
    have a₁ : l*s*Q-2*D*∑ a, |z a| ≤ ∑ i, z i.1*μ i := by
      have q : Q = ∑ a, κ a*z a^2 := by
        rw [hQ, speed, Fintype.sum_sigma]
        simp
      rw [Fintype.sum_sigma, q, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun a _ => ?_
      simp only [← mul_sum, ← bv]
      have t := abs_le.mp ((abs_mul (z a) _).le.trans (mul_le_mul_of_nonneg_left (vol a) (abs_nonneg (z a))))
      have := t.1
      simp only [D]
      nlinarith
    have a₂ : ∑ i, z i.1*μ i-D*∑ i : Σ a, Fin (κ a), |z i.1| ≤ ∑ i, z i.1*δ i := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      have t := abs_le.mp ((abs_mul (z i.1) _).le.trans (mul_le_mul_of_nonneg_left (close i) (abs_nonneg (z i.1))))
      nlinarith [t.2]
    have a₃ : 0 ≤ ∑ i : Σ a, Fin (κ a), |z i.1| := sum_nonneg fun _ _ => abs_nonneg _
    rw [hZ, size]
    nlinarith [mul_nonneg D0 a₃]
  have sq : ∑ i, (δ i-l*z i.1*s)^2 ≤ (l*s)^2*(k*(2*Real.sqrt Q+1+4*Z)) := by
    have e : ∑ i, (δ i-l*z i.1*s)^2 = ∑ i, δ i^2-2*(l*s)*∑ i, z i.1*δ i+(l*s)^2*Q := by
      rw [hQ, speed, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have e' : ∑ i, δ i^2 = ∑ i, (u' i-u i)^2 := Equiv.sum_comp π fun i => (u' i-u i)^2
    rw [e, e']
    have r := Real.sq_sqrt Q0
    have ls : 0 < l*s := mul_pos hl hs
    have a₁ := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*(l*s))
    have a₂ : k^2 ≤ k := by nlinarith
    have a₃ : (l*(Real.sqrt Q+k)*s)^2 = (l*s)^2*(Q+2*k*Real.sqrt Q+k^2) := by
      calc _ = (l*s)^2*(Real.sqrt Q^2+2*k*Real.sqrt Q+k^2) := by ring
        _ = _ := by rw [r]
    rw [a₃] at sp
    have a₄ : D = l*s*k := by simp only [D]; ring
    rw [a₄] at a₁
    nlinarith [mul_le_mul_of_nonneg_left a₂ (sq_nonneg (l*s))]
  have ls : 0 < l*s := mul_pos hl hs
  have each (i) : |μ i-l*z i.1*s| ≤ l*s*(Real.sqrt (k*(2*Real.sqrt Q+1+4*Z))+k) := by
    have a₁ := (single_le_sum (f := fun i => (δ i-l*z i.1*s)^2) (fun i _ => sq_nonneg _) (mem_univ i)).trans sq
    have a₂ : |δ i-l*z i.1*s| ≤ l*s*Real.sqrt (k*(2*Real.sqrt Q+1+4*Z)) := by
      rw [← Real.sqrt_sq ls.le, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.abs_le_sqrt a₁
    have a₃ := close i
    have a₄ : D = l*s*k := by simp only [D]; ring
    rw [a₄] at a₃
    calc |μ i-l*z i.1*s| = |(μ i-δ i)+(δ i-l*z i.1*s)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  set ω := l*s*(Real.sqrt (k*(2*Real.sqrt Q+1+4*Z))+k)
  have n0 : (⟨v, hv⟩ : V a) ≠ 0 := fun h => v0 (congrArg Subtype.val h)
  have r₁ : wnorm b u v = wnorm (y a) (w a) ⟨v, hv⟩ := h a ⟨v, hv⟩
  have r₂ : wnorm b u' v = wnorm (y a) (w' a) ⟨v, hv⟩ := h' a ⟨v, hv⟩
  rw [r₁, r₂]
  have p₁ := log_shift (y a) (u := w a) (u' := w' a) (c := l*z a*s+ω) (fun i => by
    have := (abs_le.mp (each ⟨a, i⟩)).2
    simp only [μ] at this
    linarith) n0
  have p₂ := log_shift (y a) (u := w' a) (u' := w a) (c := -(l*z a*s)+ω) (fun i => by
    have := (abs_le.mp (each ⟨a, i⟩)).1
    simp only [μ] at this
    linarith) n0
  rw [abs_le]
  constructor <;> linarith

/-- A norm with different values on different blocks is split by the blocks. -/
theorem defect_zero (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Σ a, Fin (κ a)) K W)
    (u : (Σ a, Fin (κ a)) → ℝ) (ne : ∀ a a' v v', a ≠ a' → v ∈ V a → v' ∈ V a' → v ≠ 0 → v' ≠ 0 →
      wnorm b u v ≠ wnorm b u v') : defect hV β (wnorm b u) = 0 := by
  obtain ⟨y, w, h⟩ := blocks_split β b u
  rw [defect_eq hV β y b u w h]
  let Y := hV.collectedBasis y
  let t (i) := Real.log (wnorm b u (Y i))
  have tw (i : Σ a, Fin (κ a)) : t i = w i.1 i.2 := by
    simp only [t, Y]
    rw [hV.collectedBasis_coe, h, wnorm_basis, Real.log_exp]
  have eq : wnorm b u = wnorm Y t := by
    funext v
    refine le_antisymm (le_blocks b Y u v) ?_
    by_cases v0 : v = 0
    · rw [v0, wnorm_zero, wnorm_zero]
    have : Nonempty (Σ a, Fin (κ a)) := by
      by_contra e
      rw [not_nonempty_iff] at e
      exact v0 (Y.repr.map_eq_zero_iff.mp (Subsingleton.elim _ _))
    obtain ⟨⟨a, i⟩, hi⟩ := exists_coord Y t v
    let p (a : ι) : V a := ∑ i, Y.repr v ⟨a, i⟩ • y a i
    have tot : v = ∑ a, (p a : W) := by
      conv_lhs => rw [← Y.sum_repr v, Fintype.sum_sigma]
      refine sum_congr rfl fun a _ => ?_
      simp only [p, Submodule.coe_sum, Submodule.coe_smul, Y]
      refine sum_congr rfl fun i _ => ?_
      rw [hV.collectedBasis_coe]
    have big : wnorm Y t v ≤ wnorm b u (p a) := by
      rw [hi, h, tw]
      have := coord_le (y a) (w a) (p a) i
      rwa [show (y a).repr (p a) i = Y.repr v ⟨a, i⟩ from by simp only [p]; rw [(y a).repr_sum_self]] at this
    have p0 := wnorm_pos Y t v0
    have pa : (p a : W) ≠ 0 := fun z => by
      rw [z, wnorm_zero] at big
      exact absurd big (not_le.mpr p0)
    have less (a') (ha : a' ∈ univ.erase a) : wnorm b u (p a') < wnorm b u (p a) := by
      by_cases z : (p a' : W) = 0
      · rw [z, wnorm_zero]; exact p0.trans_le big
      · refine lt_of_le_of_ne (le_trans ?_ big) (ne a' a _ _ (ne_of_mem_erase ha) (p a').2 (p a).2 z pa)
        simp only [p, Submodule.coe_sum, Submodule.coe_smul]
        refine wnorm_sum_le b u _ _ (wnorm_nonneg _ _ _) fun i _ => ?_
        rw [wnorm_smul]
        have := coord_le Y t v ⟨a', i⟩
        rw [tw] at this
        rwa [h, wnorm_basis]
    have : wnorm b u v = wnorm b u (p a) := by
      conv_lhs => rw [tot, ← add_sum_erase _ _ (mem_univ a)]
      exact wnorm_add_eq b u (sum_lt b u _ _ (p0.trans_le big) less)
    rw [this]
    exact big
  have v₁ := volume_unique b b Y u t eq
  rw [Basis.det_self, norm_one, Real.log_one] at v₁
  change ∑ i, t i-(Real.log ‖b.det Y‖+∑ i, u i) = 0
  linarith
end Blocks

section Finite
variable [ProperSpace K] {n : ℕ}

/-- In a bounded family of norms only finitely many vectors of a subspace have
to be considered on an annulus. -/
theorem finite_vectors (b₀ : Basis (Fin n) K W) (R : ℝ) (F : Submodule K W) {r₁ r₂ : ℝ} (hr : 0 < r₁) :
    ∃ T : Finset W, (∀ t ∈ T, t ∈ F ∧ t ≠ 0) ∧ ∀ v ∈ F, r₁ ≤ wnorm b₀ 0 v → wnorm b₀ 0 v ≤ r₂ →
      ∃ t ∈ T, ∀ {ι : Type} [Fintype ι] (b : Basis ι K W) (u : ι → ℝ), Near b₀ R (wnorm b u) →
        wnorm b u v = wnorm b u t := by
  classical
  let G : Set (Fin n → K) := {c | ∃ v ∈ F, b₀.equivFun v = c ∧ r₁ ≤ wnorm b₀ 0 v ∧ wnorm b₀ 0 v ≤ r₂}
  let ε : ℝ := Real.exp (-R)*Real.exp (-R)*r₁
  have ε0 : 0 < ε := by positivity
  have tb : TotallyBounded G := by
    refine (ProperSpace.isCompact_closedBall (0 : Fin n → K) |r₂|).totallyBounded.subset ?_
    rintro _ ⟨v, -, rfl, -, h⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    have := (coord_le b₀ 0 v i).trans (h.trans (le_abs_self _))
    simpa using this
  obtain ⟨t, tG, tf, cov⟩ := Metric.finite_approx_of_totallyBounded tb ε ε0
  let T := tf.toFinset.image b₀.equivFun.symm
  refine ⟨T, fun x hx => ?_, fun v hv h₁ h₂ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl, h, -⟩ := tG (tf.mem_toFinset.mp hc)
    rw [LinearEquiv.symm_apply_apply]
    refine ⟨hv, ?_⟩
    rintro rfl
    rw [wnorm_zero] at h
    exact absurd h (not_le.mpr hr)
  · obtain ⟨c, ct, hc⟩ := Set.mem_iUnion₂.mp (cov ⟨v, hv, rfl, h₁, h₂⟩)
    refine ⟨b₀.equivFun.symm c, mem_image_of_mem _ (tf.mem_toFinset.mpr ct), fun b u h => ?_⟩
    set x := b₀.equivFun.symm c with hx
    have small : wnorm b₀ 0 (x-v) < ε := by
      refine lt_of_le_of_lt (wnorm_le b₀ 0 dist_nonneg fun j => ?_) (Metric.mem_ball.mp hc)
      rw [Pi.zero_apply, Real.exp_zero, mul_one, dist_comm]
      refine le_trans (le_of_eq ?_) (dist_le_pi_dist c (b₀.equivFun v) j)
      rw [dist_eq_norm, map_sub, _root_.sub_apply]
      congr 2
      exact congrFun (b₀.equivFun.apply_symm_apply c) j
    have : x = v+(x-v) := by abel
    rw [this]
    refine (wnorm_add_eq b u ?_).symm
    have a₁ := (h (x-v)).1.trans_lt (mul_lt_mul_of_pos_left small (Real.exp_pos R))
    refine a₁.trans_le ?_
    calc Real.exp R*ε = Real.exp (-R)*r₁ := by
          simp only [ε]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-R)*(Real.exp R*wnorm b u v) := mul_le_mul_of_nonneg_left (h₁.trans (h v).2) (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
end Finite

theorem exists_gap {P : Type*} [Finite P] (f : P → ℝ) (h : ∀ p, 0 < f p) : ∃ γ : ℝ, 0 < γ ∧ ∀ p, γ ≤ f p := by
  rcases isEmpty_or_nonempty P with e | e
  · exact ⟨1, one_pos, fun p => e.elim p⟩
  · obtain ⟨p, hp⟩ := Finite.exists_min f
    exact ⟨f p, h p, hp⟩

section Main
variable [ProperSpace K] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The splitting theorem. `l` is the scale of the target, `ℓ` is the affine
model of the volumes of the blocks. -/
theorem splitting (b₀ : Basis (Fin n) K W) (R : ℝ) {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}
    (β : ∀ a, Basis (Fin (κ a)) K (V a)) {z : ι → ℝ} (hz : Function.Injective z)
    (μ : Measure E) [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) {L C B : ℝ} (L0 : 0 ≤ L) (C0 : 0 ≤ C) (B0 : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : E → E → ℝ) (_ : ∀ x, Kernel μ L (ρ x)) (l : ℝ) (_ : 0 < l) (N : E → W → ℝ) (ℓ : ι → E → ℝ),
      (Continuous fun p : E × E => ρ p.1 p.2) →
      (∀ x x' : E, ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → ∫ y, |ρ x' y-ρ x y| ∂μ ≤ δ*‖x'-x‖) →
      (∀ x, ‖x‖ ≤ 1 → ∃ (b : Basis (Σ a, Fin (κ a)) K W) (u : (Σ a, Fin (κ a)) → ℝ), N x = wnorm b u) →
      (∀ x, Near b₀ R (N x)) → (∀ v, Continuous fun x => N x v) →
      (∀ a, Continuous fun x => bvol β (N x) a) → (∀ x, lvol (hV.collectedBasis β) (N x) = 0) →
      (∀ a, Continuous (ℓ a)) → (∀ x, ∑ a, ℓ a x = 0) → (∀ a x s, ℓ a (x+s • e) = ℓ a x+κ a*z a*s) →
      (∀ x s, 0 < s → ‖x‖ ≤ 1 → ‖x+s • e‖ ≤ 1 → ∃ (b : Basis (Σ a, Fin (κ a)) K W)
        (u u' : (Σ a, Fin (κ a)) → ℝ), N x = wnorm b u ∧ N (x+s • e) = wnorm b u' ∧
          ∑ i, (u' i-u i)^2 ≤ (l*(Real.sqrt (speed κ z)+δ)*s)^2) →
      (∀ a x, ‖x‖ ≤ 1 → |bvol β (N x) a/l-ℓ a x| ≤ δ) →
      (∀ a (x y : E), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |(bvol β (N y) a/l-ℓ a y)-(bvol β (N x) a/l-ℓ a x)| ≤ B*‖y-x‖) →
      (∀ a (x : E) t, 0 < t → ‖x‖+t ≤ 1 → bvol β (N x) a/l-ℓ a x ≤
        mean μ (ρ x) t (fun x => bvol β (N x) a/l-ℓ a x) x+δ*t^2) →
      (∀ x t, 0 < t → ‖x‖+t ≤ 1 → defect hV β (N x)*μ.real (Metric.closedBall x t) ≤
        C*∫ y in Metric.closedBall x t, defect hV β (N y) ∂μ+l*δ*t^2*μ.real (Metric.closedBall x t)) →
      ∃ (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ),
        N 0 = wnorm (hV.collectedBasis y) w := by
  -- the finitely many vectors which have to be compared
  obtain ⟨q, q0, hq⟩ := exists_scale b₀
  let r₁ : ℝ := min q (Real.exp (-R)*Real.exp (-R)*q)
  let r₂ : ℝ := max 1 (Real.exp R*Real.exp R)
  have r0 : 0 < r₁ := lt_min (q0) (by positivity)
  choose T hT cov using fun a => finite_vectors b₀ R (V a) (r₂ := r₂) r0
  let P := {p : (Σ a, T a) × (Σ a, T a) // p.1.1 ≠ p.2.1}
  have : Fintype P := Fintype.ofFinite P
  -- the constants
  obtain ⟨γ, γ0, hγ⟩ := exists_gap (fun p : {p : ι × ι // p.1 ≠ p.2} => |z p.1.1-z p.1.2|)
    fun p => abs_pos.mpr (sub_ne_zero.mpr (hz.ne p.2))
  let B₁ : ℝ := 2*Real.sqrt (speed κ z)+1+4*size κ z
  have Z0 : 0 ≤ size κ z :=
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have B₁0 : 0 < B₁ := by
    have := Real.sqrt_nonneg (speed κ z)
    simp only [B₁]
    linarith
  let k : ℝ := min 1 (min (γ/8) (γ^2/64/B₁))
  have k0 : 0 < k := lt_min one_pos (lt_min (by positivity) (by positivity))
  have k1 : k ≤ 1 := min_le_left _ _
  have k2 : k ≤ γ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : Real.sqrt (k*B₁) ≤ γ/8 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : k ≤ γ^2/64/B₁ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ B₁0] at this
    linarith
  obtain ⟨δ₀, δ₀0, main⟩ := thin_zero (ι := ι) (P := P) μ he L0 C0 B0 k0
  let m : ℝ := Fintype.card ι
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have δle : min k (δ₀/(1+m)) ≤ δ₀/(1+m) := min_le_right _ _
  have δpos : 0 < min k (δ₀/(1+m)) := lt_min k0 (by positivity)
  refine ⟨min k (δ₀/(1+m)), δpos, ?_⟩
  set δ := min k (δ₀/(1+m))
  have δm : (1+m)*δ ≤ δ₀ := by
    rw [le_div_iff₀ (by positivity)] at δle
    linarith
  have δδ : δ ≤ δ₀ := by nlinarith [mul_nonneg m0 δpos.le]
  have δk : δ ≤ k := min_le_left _ _
  intro ρ ker l l0 N ℓ cρ vary split near cN cb vol cℓ sℓ aℓ spd small lip mv sub
  let v (a : ι) (x : E) : ℝ := bvol β (N x) a/l-ℓ a x
  let g (x : E) : ℝ := defect hV β (N x)/l
  let f (p : P) (x : E) : ℝ := Real.log (N x p.1.1.2)-Real.log (N x p.1.2.2)
  have pos {x : E} (hx : ‖x‖ ≤ 1) {t : W} (h : t ≠ 0) : 0 < N x t := by
    obtain ⟨b, u, e⟩ := split x hx
    rw [e]; exact wnorm_pos b u h
  have pos' (x : E) {t : W} (h : t ≠ 0) : N x t ≠ 0 := fun z => by
    have := (near x t).2
    rw [z, mul_zero] at this
    exact absurd this (not_le.mpr (wnorm_pos b₀ 0 h))
  have gs (x : E) : g x = ∑ a, v a x := by
    simp only [g, v, defect]
    rw [vol, sub_zero, sum_sub_distrib, sℓ, sub_zero, sum_div]
  have cv (a) : Continuous (v a) := ((cb a).div_const l).sub (cℓ a)
  have cg : Continuous g := by
    rw [show g = fun x => ∑ a, v a x from funext gs]
    fun_prop
  have g0 (x : E) (hx : ‖x‖ ≤ 1) : 0 ≤ g x := by
    obtain ⟨b, u, e⟩ := split x hx
    simp only [g]
    rw [e]
    exact div_nonneg (defect_nonneg hV β b u) l0.le
  have key : g 0 = 0 := by
    refine main ρ ker v g f cρ (fun x x' hx hx' => (vary x x' hx hx').trans
      (mul_le_mul_of_nonneg_right δδ (norm_nonneg _))) cv cg (fun p => ?_) (fun x _ => gs x) g0 (fun x hx => ?_)
      (fun a x hx => (small a x hx).trans δδ) lip (fun a x t t0 h => (mv a x t t0 h).trans ?_)
      (fun x t t0 h => ?_) (fun x hx ne => ?_) (fun p x s h s0 hx hx' z₁ z₂ g₁ g₂ hv => ?_)
    · exact ((cN _).log fun x => pos' x (hT _ _ p.1.1.2.2).2).sub
        ((cN _).log fun x => pos' x (hT _ _ p.1.2.2.2).2)
    · rw [gs]
      refine (sum_le_card_nsmul _ _ δ fun a _ => (le_abs_self _).trans (small a x hx)).trans ?_
      rw [nsmul_eq_mul]
      change m*δ ≤ _
      linarith
    · have := mul_le_mul_of_nonneg_right δδ (sq_nonneg t)
      linarith
    · have := div_le_div_of_nonneg_right (sub x t t0 h) l0.le
      simp only [g, integral_div]
      have V0 : 0 ≤ t^2*μ.real (Metric.closedBall x t) := by positivity
      calc _ = defect hV β (N x)*μ.real (Metric.closedBall x t)/l := by ring
        _ ≤ _ := this
        _ = C*((∫ y in Metric.closedBall x t, defect hV β (N y) ∂μ)/l)+δ*(t^2*μ.real (Metric.closedBall x t)) := by
          field_simp
        _ ≤ C*((∫ y in Metric.closedBall x t, defect hV β (N y) ∂μ)/l)+δ₀*(t^2*μ.real (Metric.closedBall x t)) := by
          have := mul_le_mul_of_nonneg_right δδ V0
          linarith
        _ = _ := by ring
    · -- a defect gives two vectors of the same length in different blocks
      obtain ⟨b, u, e⟩ := split x hx
      have : ¬∀ a a' v v', a ≠ a' → v ∈ V a → v' ∈ V a' → v ≠ 0 → v' ≠ 0 → wnorm b u v ≠ wnorm b u v' :=
        fun h => ne (by simp only [g]; rw [e, defect_zero hV β b u h, zero_div])
      push Not at this
      obtain ⟨a, a', v, v', aa, hv, hv', v0, v0', eq⟩ := this
      have nb : Near b₀ R (wnorm b u) := e ▸ near x
      obtain ⟨d, d0, l₁, l₂⟩ := hq v v0
      rw [← wnorm_smul] at l₁ l₂
      have eq' : wnorm b u (d • v) = wnorm b u (d • v') := by rw [wnorm_smul, wnorm_smul, eq]
      have n₁ := nb (d • v)
      have n₂ := nb (d • v')
      have l₃ : Real.exp (-R)*Real.exp (-R)*q ≤ wnorm b₀ 0 (d • v') := by
        have a₁ := l₁.trans n₁.2
        rw [eq'] at a₁
        have a₂ := a₁.trans (mul_le_mul_of_nonneg_left n₂.1 (Real.exp_pos R).le)
        calc _ ≤ Real.exp (-R)*Real.exp (-R)*(Real.exp R*(Real.exp R*wnorm b₀ 0 (d • v'))) :=
              mul_le_mul_of_nonneg_left a₂ (by positivity)
          _ = (Real.exp (-R)*Real.exp R)*(Real.exp (-R)*Real.exp R)*wnorm b₀ 0 (d • v') := by ring
          _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, one_mul]
      have l₄ : wnorm b₀ 0 (d • v') ≤ Real.exp R*Real.exp R := by
        have a₁ := n₂.2
        rw [← eq'] at a₁
        calc _ ≤ _ := a₁
          _ ≤ Real.exp R*(Real.exp R*1) := mul_le_mul_of_nonneg_left
            (n₁.1.trans (mul_le_mul_of_nonneg_left l₂ (Real.exp_pos R).le)) (Real.exp_pos R).le
          _ = _ := by rw [mul_one]
      obtain ⟨t, tT, ht⟩ := cov a (d • v) ((V a).smul_mem d hv) ((min_le_left _ _).trans l₁)
        (l₂.trans (le_max_left _ _))
      obtain ⟨t', tT', ht'⟩ := cov a' (d • v') ((V a').smul_mem d hv') ((min_le_right _ _).trans l₃)
        (l₄.trans (le_max_right _ _))
      refine ⟨⟨(⟨a, t, tT⟩, ⟨a', t', tT'⟩), aa⟩, ?_⟩
      simp only [f]
      rw [e, ← ht b u nb, ← ht' b u nb, eq', sub_self]
    · -- two equalities on one line are close to each other
      by_contra big
      rw [not_lt] at big
      obtain ⟨b, u, u', e₁, e₂, sp⟩ := spd x s s0 hx hx'
      have d₁ : defect hV β (wnorm b u) ≤ l*k*s := by
        have := (div_le_iff₀ l0).mp (g₁.trans big)
        rw [e₁] at this
        linarith
      have d₂ : defect hV β (wnorm b u') ≤ l*k*s := by
        have := (div_le_iff₀ l0).mp (g₂.trans big)
        rw [e₂] at this
        linarith
      have vl (a) : |bvol β (wnorm b u') a-bvol β (wnorm b u) a-l*(κ a*z a*s)| ≤ 2*(l*k*s) := by
        have h₁ := (hv a).trans (add_le_add_right big (k*s))
        have h₂ : bvol β (wnorm b u') a-bvol β (wnorm b u) a-l*(κ a*z a*s) = l*(v a (x+s • e)-v a x) := by
          simp only [v]
          rw [aℓ, e₁, e₂]
          field_simp
          ring
        rw [h₂, abs_mul, abs_of_pos l0]
        have := mul_le_mul_of_nonneg_left h₁ l0.le
        linarith
      have sp' : ∑ i, (u' i-u i)^2 ≤ (l*(Real.sqrt (speed κ z)+k)*s)^2 := by
        refine sp.trans (pow_le_pow_left₀ ?_ ?_ 2)
        · have := Real.sqrt_nonneg (speed κ z)
          positivity
        · gcongr
      have m₁ := moved_vol hV β b u u' z l0 k0.le k1 s0 d₁ d₂ vl sp' _ _ (hT _ _ p.1.1.2.2).1 (hT _ _ p.1.1.2.2).2
      have m₂ := moved_vol hV β b u u' z l0 k0.le k1 s0 d₁ d₂ vl sp' _ _ (hT _ _ p.1.2.2.2).1 (hT _ _ p.1.2.2.2).2
      simp only [f] at z₁ z₂
      rw [e₁] at z₁
      rw [e₂] at z₂
      have gap : γ ≤ |z p.1.1.1-z p.1.2.1| := hγ ⟨(p.1.1.1, p.1.2.1), p.2⟩
      have ls : 0 < l*s := mul_pos l0 s0
      have w : l*s*(Real.sqrt (k*(2*Real.sqrt (speed κ z)+1+4*size κ z))+k) ≤ l*s*(γ/4) :=
        mul_le_mul_of_nonneg_left (by change Real.sqrt (k*B₁)+k ≤ _; linarith) ls.le
      have m₁' := abs_le.mp (m₁.trans w)
      have m₂' := abs_le.mp (m₂.trans w)
      have : l*s*|z p.1.1.1-z p.1.2.1| ≤ l*s*(γ/2) := by
        rw [← abs_of_pos ls, ← abs_mul, abs_of_pos ls, abs_le]
        constructor <;> linarith [m₁'.1, m₁'.2, m₂'.1, m₂'.2]
      have := (le_of_mul_le_mul_left this ls)
      linarith
  obtain ⟨b, u, e⟩ := split 0 (by simp)
  have z : defect hV β (wnorm b u) = 0 := by
    rw [← e]
    simpa [g, l0.ne'] using key
  rw [e]
  exact split_of_defect hV β b u z
end Main
end HarmonicMaps
