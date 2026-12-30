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

public import LeanK6.SphereIntegrality.HarmonicMaps.Distance
public import LeanK6.SphereIntegrality.HarmonicMaps.Bary
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The space of split norms

The split norms form a metric space `Bld`. The distance to a point is convex
along the segments of an apartment (`dist_convex`). Its square satisfies
the quadratic convexity inequality for nonpositive curvature. -/
noncomputable section
namespace HarmonicMaps
open Module Finset

variable (K : Type*) [NormedField K] [IsUltrametricDist K]
  (W : Type*) [AddCommGroup W] [Module K W] (n : ℕ)

/-- The norms with an orthogonal basis. -/
def Bld : Type _ := {N : W → ℝ // ∃ (b : Basis (Fin n) K W) (u : Fin n → ℝ), N = wnorm b u}

variable {K W n}

namespace Bld

/-- The point of an apartment. -/
def pt (b : Basis (Fin n) K W) (u : Fin n → ℝ) : Bld K W n := ⟨wnorm b u, b, u, rfl⟩

theorem pt_eq {b c : Basis (Fin n) K W} {u v : Fin n → ℝ} : pt b u = pt c v ↔ wnorm b u = wnorm c v :=
  Subtype.ext_iff

theorem exists_pt (x : Bld K W n) : ∃ b u, x = pt b u := by
  obtain ⟨N, b, u, h⟩ := x
  exact ⟨b, u, Subtype.ext h⟩

theorem exists_common (x y : Bld K W n) : ∃ b u v, x = pt b u ∧ y = pt b v := by
  obtain ⟨b, u, rfl⟩ := exists_pt x
  obtain ⟨c, v, rfl⟩ := exists_pt y
  obtain ⟨e, w, w', h, h'⟩ := common b c u v
  exact ⟨e, w, w', pt_eq.mpr h, pt_eq.mpr h'⟩

/-- The distance is the Euclidean distance in a common apartment. -/
def gap (x y : Bld K W n) : ℝ := Real.sqrt (∑ i, ((exists_common x y).choose_spec.choose_spec.choose i-
  (exists_common x y).choose_spec.choose i)^2)

theorem length_unique {b c : Basis (Fin n) K W} {u v u' v' : Fin n → ℝ} (h : wnorm b u = wnorm c u')
    (h' : wnorm b v = wnorm c v') : Real.sqrt (∑ i, (v i-u i)^2) = Real.sqrt (∑ i, (v' i-u' i)^2) := by
  have one {b c : Basis (Fin n) K W} {u v u' v' : Fin n → ℝ} (h : wnorm b u = wnorm c u')
      (h' : wnorm b v = wnorm c v') : Real.sqrt (∑ i, (v i-u i)^2) ≤ Real.sqrt (∑ i, (v' i-u' i)^2) := by
    have := triangle h (c := c) (u' := v') (v' := v') (v'' := v') rfl h'
    simpa using this
  exact le_antisymm (one h h') (one h.symm h'.symm)

theorem gap_pt (b : Basis (Fin n) K W) (u v : Fin n → ℝ) :
    gap (pt b u) (pt b v) = Real.sqrt (∑ i, (v i-u i)^2) := by
  have h := (exists_common (pt b u) (pt b v)).choose_spec.choose_spec.choose_spec
  exact (length_unique (pt_eq.mp h.1) (pt_eq.mp h.2)).symm

instance : MetricSpace (Bld K W n) where
  dist := gap
  dist_self x := by
    obtain ⟨b, u, rfl⟩ := exists_pt x
    rw [gap_pt]
    simp
  dist_comm x y := by
    obtain ⟨b, u, v, rfl, rfl⟩ := exists_common x y
    rw [gap_pt, gap_pt]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  dist_triangle x y z := by
    obtain ⟨e, w, w'', hx, hz⟩ := exists_common x z
    obtain ⟨b, u, u', hx', hy⟩ := exists_common x y
    obtain ⟨c, v', v'', hy', hz'⟩ := exists_common y z
    have t := triangle (pt_eq.mp (hx.symm.trans hx')) (pt_eq.mp (hy.symm.trans hy')) (pt_eq.mp (hz.symm.trans hz'))
    rw [← gap_pt e, ← gap_pt b, ← gap_pt c, ← hx, ← hz, ← hx', ← hy, ← hy', ← hz'] at t
    exact t
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨b, u, v, rfl, rfl⟩ := exists_common x y
    change gap _ _ = _ at h
    rw [gap_pt, Real.sqrt_eq_zero (sum_nonneg fun _ _ => sq_nonneg _),
      sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
    congr 1
    funext i
    have := pow_eq_zero_iff (two_ne_zero) |>.mp (h i (mem_univ i))
    linarith

theorem dist_pt (b : Basis (Fin n) K W) (u v : Fin n → ℝ) :
    dist (pt b u) (pt b v) = Real.sqrt (∑ i, (v i-u i)^2) := gap_pt b u v

theorem dist_sq (b : Basis (Fin n) K W) (u v : Fin n → ℝ) :
    dist (pt b u) (pt b v)^2 = ∑ i, (v i-u i)^2 := by
  rw [dist_pt, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

/-- The point of a segment. -/
def line (b : Basis (Fin n) K W) (u v : Fin n → ℝ) (t : ℝ) : Bld K W n := pt b fun i => u i+t*(v i-u i)

theorem line_zero (b : Basis (Fin n) K W) (u v : Fin n → ℝ) : line b u v 0 = pt b u := by simp [line]

theorem line_one (b : Basis (Fin n) K W) (u v : Fin n → ℝ) : line b u v 1 = pt b v := by simp [line]

theorem dist_line (b : Basis (Fin n) K W) (u v : Fin n → ℝ) (s t : ℝ) :
    dist (line b u v s) (line b u v t) = |t-s| * dist (pt b u) (pt b v) := by
  rw [line, line, dist_pt, dist_pt, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem fam_pos {j : ℕ} (e b : Basis (Fin n) K W) (u : Fin n → ℝ) {f : Fin j → Fin n}
    (inj : Function.Injective f) : 0 < fam b u (e ∘ f) := by
  obtain ⟨d, w, w', h, h'⟩ := common b e u 0
  have t := fam_basis e 0 inj
  rw [fam_congr h'] at t
  have p : 0 < fam d w' (e ∘ f) := by rw [t]; exact Real.exp_pos _
  rw [fam_congr h]
  exact (fam_move d w w' _ p).choose_spec.2.1

/-- The size of a wedge is convex along a segment. -/
theorem fam_convex {j : ℕ} (b : Basis (Fin n) K W) (u v : Fin n → ℝ) (y : Fin j → W) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (hu : 0 < fam b u y) (_ : 0 < fam b v y) (ht : 0 < fam b (fun i => u i+t*(v i-u i)) y) :
    Real.log (fam b (fun i => u i+t*(v i-u i)) y) ≤ (1-t)*Real.log (fam b u y)+t*Real.log (fam b v y) := by
  have ne : Nonempty (Fin j → Fin n) := by
    by_contra no
    rw [not_nonempty_iff] at no
    rw [fam, Real.iSup_of_isEmpty] at hu
    exact lt_irrefl _ hu
  obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin j → Fin n => ‖(slice b y f).det‖*Real.exp (∑ a, (u (f a)+t*(v (f a)-u (f a)))))
  have hf : ‖(slice b y f).det‖*Real.exp (∑ a, (u (f a)+t*(v (f a)-u (f a)))) =
      fam b (fun i => u i+t*(v i-u i)) y := hf
  have d0 : 0 < ‖(slice b y f).det‖ := by
    rw [← hf] at ht
    exact pos_of_mul_pos_left ht (Real.exp_pos _).le
  have a₁ := Real.log_le_log (by positivity) (fam_ge b u y f)
  have a₂ := Real.log_le_log (by positivity) (fam_ge b v y f)
  rw [Real.log_mul d0.ne' (Real.exp_ne_zero _), Real.log_exp] at a₁ a₂
  rw [← hf, Real.log_mul d0.ne' (Real.exp_ne_zero _), Real.log_exp, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  nlinarith [mul_le_mul_of_nonneg_left a₁ (sub_nonneg.mpr t1), mul_le_mul_of_nonneg_left a₂ t0]

/-- The distance to a point is convex along a segment. -/
theorem dist_convex (b : Basis (Fin n) K W) (u v : Fin n → ℝ) (z : Bld K W n) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    dist (line b u v t) z ≤ (1-t)*dist (pt b u) z+t*dist (pt b v) z := by
  obtain ⟨e, w, ζ, hm, hz⟩ := exists_common (line b u v t) z
  obtain ⟨c, p, ζ₁, hu, hz₁⟩ := exists_common (pt b u) z
  obtain ⟨d, q, ζ₂, hv, hz₂⟩ := exists_common (pt b v) z
  have m0 := sub_nonneg.mpr t1
  have key (J : Finset (Fin n)) : ∃ J₁ J₂ : Finset (Fin n), J₁.card = J.card ∧ J₂.card = J.card ∧
      ∑ i ∈ J, (w i-ζ i) ≤ ∑ i ∈ J₁, (1-t)*(p i-ζ₁ i)+∑ i ∈ J₂, t*(q i-ζ₂ i) := by
    let f : Fin J.card → Fin n := fun a => (J.equivFin.symm a).val
    have inj : Function.Injective f := Subtype.val_injective.comp J.equivFin.symm.injective
    have s (g : Fin n → ℝ) : ∑ a, g (f a) = ∑ i ∈ J, g i := by
      rw [← J.sum_coe_sort]
      exact (J.equivFin.symm.sum_comp fun x : J => g x)
    have tm := fam_basis e w inj
    have tz := fam_basis e ζ inj
    rw [← fam_congr (pt_eq.mp hm)] at tm
    have tz₁ := tz
    have tz₂ := tz
    rw [fam_congr (pt_eq.mp (hz.symm.trans hz₁))] at tz₁
    rw [fam_congr (pt_eq.mp (hz.symm.trans hz₂))] at tz₂
    have c₁ := fam_convex b u v (e ∘ f) t0 t1 (fam_pos e b u inj) (fam_pos e b v inj) (fam_pos e b _ inj)
    obtain ⟨g₁, i₁, -, m₁⟩ := fam_move c ζ₁ p (e ∘ f) (fam_pos e c p inj)
    obtain ⟨g₂, i₂, -, m₂⟩ := fam_move d ζ₂ q (e ∘ f) (fam_pos e d q inj)
    rw [← fam_congr (pt_eq.mp hu), tz₁, Real.log_exp, s] at m₁
    rw [← fam_congr (pt_eq.mp hv), tz₂, Real.log_exp, s] at m₂
    rw [tm, Real.log_exp, s] at c₁
    refine ⟨univ.map ⟨g₁, i₁⟩, univ.map ⟨g₂, i₂⟩, by simp, by simp, ?_⟩
    rw [sum_map, sum_map, sum_sub_distrib, ← mul_sum, ← mul_sum]
    simp only [Function.Embedding.coeFn_mk]
    nlinarith [mul_le_mul_of_nonneg_left m₁ m0, mul_le_mul_of_nonneg_left m₂ t0]
  have full : ∑ i, (w i-ζ i) = ∑ i, (1-t)*(p i-ζ₁ i)+∑ i, t*(q i-ζ₂ i) := by
    have e₁ := sum_change (pt_eq.mp (hu.symm.trans rfl)) (pt_eq.mp (hz₁.symm.trans hz)) (pt_eq.mp hm)
    have e₂ := sum_change (pt_eq.mp (hv.symm.trans rfl)) (pt_eq.mp (hz₂.symm.trans hz)) (pt_eq.mp hm)
    rw [← mul_sum, ← mul_sum]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at e₁ e₂ ⊢
    linear_combination (1-t)*e₁+t*e₂
  have := length_le _ _ _ key full
  have sc (x : ℝ) (hx : 0 ≤ x) (a : Fin n → ℝ) :
      Real.sqrt (∑ i, (x*a i)^2) = x*Real.sqrt (∑ i, a i^2) := by
    simp only [mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx]
  rw [sc _ m0 fun i => p i-ζ₁ i, sc _ t0 fun i => q i-ζ₂ i] at this
  rw [dist_comm _ z, dist_comm _ z, dist_comm _ z]
  calc dist z (line b u v t) = Real.sqrt (∑ i, (w i-ζ i)^2) := by rw [hm, hz, dist_pt]
    _ ≤ _ := this
    _ = _ := by rw [← dist_pt c, ← dist_pt d, ← hu, ← hv, ← hz₁, ← hz₂]
/-- Two norms at a small distance are comparable. -/
theorem val_le (x y : Bld K W n) (v : W) : x.val v ≤ Real.exp (dist x y)*y.val v := by
  obtain ⟨b, u, w, rfl, rfl⟩ := exists_common x y
  change wnorm b u v ≤ _*wnorm b w v
  refine wnorm_le b u (mul_nonneg (Real.exp_pos _).le (wnorm_nonneg _ _ _)) fun i => ?_
  have h : u i ≤ dist (pt b u) (pt b w)+w i := by
    have := Real.abs_le_sqrt (single_le_sum (f := fun i => (w i-u i)^2) (fun i _ => sq_nonneg _) (mem_univ i))
    rw [← dist_pt b] at this
    linarith [(abs_le.mp this).1]
  calc ‖b.repr v i‖*Real.exp (u i) ≤ ‖b.repr v i‖*(Real.exp (dist (pt b u) (pt b w))*Real.exp (w i)) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (norm_nonneg _)
    _ = Real.exp (dist (pt b u) (pt b w))*(‖b.repr v i‖*Real.exp (w i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coord_le b w v i) (Real.exp_pos _).le

theorem near_of (b : Basis (Fin n) K W) (x : Bld K W n) {R : ℝ} (h : dist x (pt b 0) ≤ R) : Near b R x.val := by
  have e := Real.exp_le_exp.mpr h
  refine fun v => ⟨(val_le x (pt b 0) v).trans ?_, (val_le (pt b 0) x v).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right e (wnorm_nonneg _ _ _)
  · rw [dist_comm]
    refine mul_le_mul_of_nonneg_right e ?_
    obtain ⟨c, u, rfl⟩ := exists_pt x
    exact wnorm_nonneg _ _ _

/-- The segment does not depend on the apartment. -/
theorem line_unique {b c : Basis (Fin n) K W} {u v u' v' : Fin n → ℝ} (h : pt b u = pt c u')
    (h' : pt b v = pt c v') {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : line b u v t = line c u' v' t := by
  have one {b c : Basis (Fin n) K W} {u v u' v' : Fin n → ℝ} (h : wnorm b u = wnorm c u')
      (h' : wnorm b v = wnorm c v') (x : W) :
      wnorm b (fun i => u i+t*(v i-u i)) x ≤ wnorm c (fun i => u' i+t*(v' i-u' i)) x := by
    conv_lhs => rw [← c.sum_repr x]
    refine wnorm_sum_le b _ _ _ (wnorm_nonneg _ _ _) fun i _ => ?_
    rw [wnorm_smul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (coord_le c _ x i)
    refine wnorm_le b _ (Real.exp_pos _).le fun j => ?_
    by_cases z : b.repr (c i) j = 0
    · rw [z, norm_zero, zero_mul]; exact (Real.exp_pos _).le
    have p := norm_pos_iff.mpr z
    have a₁ := coord_le b u (c i) j
    have a₂ := coord_le b v (c i) j
    rw [h, wnorm_basis, ← Real.exp_log p, ← Real.exp_add, Real.exp_le_exp] at a₁
    rw [h', wnorm_basis, ← Real.exp_log p, ← Real.exp_add, Real.exp_le_exp] at a₂
    rw [← Real.exp_log p, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left a₁ (sub_nonneg.mpr t1), mul_le_mul_of_nonneg_left a₂ t0]
  have h := pt_eq.mp h
  have h' := pt_eq.mp h'
  exact pt_eq.mpr (funext fun x => le_antisymm (one h h' x) (one h.symm h'.symm x))

theorem line_sub (b : Basis (Fin n) K W) (u v : Fin n → ℝ) (r s t : ℝ) :
    line b (fun i => u i+r*(v i-u i)) (fun i => u i+s*(v i-u i)) t = line b u v (r+t*(s-r)) := by
  unfold line
  congr 1; funext i; ring

/-- The square of the distance in an apartment. -/
theorem flat_sq (b : Basis (Fin n) K W) (p q ζ : Fin n → ℝ) (t : ℝ) :
    dist (line b p q t) (pt b ζ)^2 = (1-t)*dist (pt b p) (pt b ζ)^2+t*dist (pt b q) (pt b ζ)^2-
      t*(1-t)*dist (pt b p) (pt b q)^2 := by
  rw [line, dist_sq, dist_sq, dist_sq, dist_sq, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The quadratic convexity inequality for squared distance along a segment. -/
theorem bruhat_tits [ProperSpace K] (b : Basis (Fin n) K W) (u v : Fin n → ℝ) (z : Bld K W n) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : dist (line b u v t) z^2 ≤
      (1-t)*dist (pt b u) z^2+t*dist (pt b v) z^2-t*(1-t)*dist (pt b u) (pt b v)^2 := by
  let L := dist (pt b u) (pt b v)
  let F (s : ℝ) : ℝ := dist (line b u v s) z
  let H (s : ℝ) : ℝ := F s^2-(1-s)*F 0^2-s*F 1^2+s*(1-s)*L^2
  have F0 (s) : 0 ≤ F s := dist_nonneg
  have L0 : 0 ≤ L := dist_nonneg
  have cl : Continuous (line b u v) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, L0⟩) fun s s' => ?_).continuous
    rw [dist_line, Real.dist_eq, abs_sub_comm, mul_comm]
    exact le_rfl
  have cF : Continuous F := cl.dist continuous_const
  have cH : Continuous H := by simp only [H]; fun_prop
  have H0 : H 0 = 0 := by simp [H]
  have H1 : H 1 = 0 := by simp [H]
  suffices H t ≤ 0 by
    have e₀ : F 0 = dist (pt b u) z := by simp only [F, line_zero]
    have e₁ : F 1 = dist (pt b v) z := by simp only [F, line_one]
    simp only [H, e₀, e₁] at this
    change F t^2 ≤ _-_*L^2
    linarith
  -- the convexity of the distance on symmetric points
  have conv (s r : ℝ) : F s^2 ≤ (F (s+r)^2+F (s-r)^2)/2 := by
    have h := dist_convex b (fun i => u i+(s-r)*(v i-u i)) (fun i => u i+(s+r)*(v i-u i)) z
      (t := 1/2) (by norm_num) (by norm_num)
    rw [line_sub] at h
    have e : s-r+1/2*(s+r-(s-r)) = s := by ring
    rw [e] at h
    have h : F s ≤ (1-1/2)*F (s-r)+1/2*F (s+r) := h
    nlinarith [F0 s, F0 (s-r), F0 (s+r), sq_nonneg (F (s-r)-F (s+r)), mul_self_le_mul_self (F0 s) h]
  have conv' (s r : ℝ) : 2*H s ≤ H (s+r)+H (s-r)+2*L^2*r^2 := by
    have := conv s r
    simp only [H]
    nlinarith
  by_contra pos
  rw [not_le] at pos
  -- the first maximum
  obtain ⟨m, hm, max⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1) ⟨0, by simp⟩ cH.continuousOn
  have M0 : 0 < H m := pos.trans_le (max ⟨t0, t1⟩)
  let S := Set.Icc (0 : ℝ) 1 ∩ {s | H s = H m}
  have cS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq cH continuous_const)
  obtain ⟨s₀, ⟨h₀, e₀⟩, least⟩ := cS.exists_isLeast ⟨m, hm, rfl⟩
  have e₀ : H s₀ = H m := e₀
  have p₀ : 0 < s₀ := lt_of_le_of_ne h₀.1 fun h => by rw [← h, H0] at e₀; exact M0.ne e₀
  have p₁ : s₀ < 1 := lt_of_le_of_ne h₀.2 fun h => by rw [h, H1] at e₀; exact M0.ne e₀
  have below (s : ℝ) (h : 0 ≤ s) (h' : s < s₀) : H s < H m :=
    lt_of_le_of_ne (max ⟨h, h'.le.trans h₀.2⟩) fun e => absurd (least ⟨⟨h, h'.le.trans h₀.2⟩, e⟩) (not_le.mpr h')
  -- finitely many apartments contain the segment and the point
  obtain ⟨k, A, hA⟩ := finite_frames b (dist (pt b u) (pt b 0)+dist z (pt b 0)+L)
  have cover (s : ℝ) (h : 0 ≤ s) (h' : s ≤ 1) : ∃ (a : Fin k) (w ζ : Fin n → ℝ),
      line b u v s = pt (A a) w ∧ z = pt (A a) ζ := by
    obtain ⟨c, w, ζ, h₁, h₂⟩ := exists_common (line b u v s) z
    have d : dist (line b u v s) (pt b u) ≤ L := by
      have := dist_line b u v s 0
      rw [line_zero, zero_sub, abs_neg, abs_of_nonneg h] at this
      rw [this]
      exact mul_le_of_le_one_left L0 h'
    have n₁ := near_of b (line b u v s) (R := dist (pt b u) (pt b 0)+dist z (pt b 0)+L) (by
      have := dist_triangle (line b u v s) (pt b u) (pt b 0)
      linarith [dist_nonneg (x := z) (y := pt b 0)])
    have n₂ := near_of b z (R := dist (pt b u) (pt b 0)+dist z (pt b 0)+L) (by
      linarith [dist_nonneg (x := pt b u) (y := pt b 0)])
    rw [show (line b u v s).val = wnorm c w from congrArg Subtype.val h₁] at n₁
    rw [show z.val = wnorm c ζ from congrArg Subtype.val h₂] at n₂
    obtain ⟨a, w', ζ', e₁, e₂⟩ := hA c c w ζ n₁ n₂
    exact ⟨a, w', ζ', h₁.trans (pt_eq.mpr e₁), h₂.trans (pt_eq.mpr e₂)⟩
  -- on points of one apartment the function is affine
  have affine {a : Fin k} {r s s' : ℝ} {w w' ζ : Fin n → ℝ} (h : line b u v r = pt (A a) w)
      (h' : line b u v s' = pt (A a) w') (hz : z = pt (A a) ζ) (l₁ : r < s) (l₂ : s < s') :
      (s'-r)*H s = (s'-s)*H r+(s-r)*H s' := by
    have d0 : 0 < s'-r := by linarith
    let θ := (s-r)/(s'-r)
    have θ0 : 0 ≤ θ := div_nonneg (by linarith) d0.le
    have θ1 : θ ≤ 1 := (div_le_one d0).mpr (by linarith)
    have θs : θ*(s'-r) = s-r := div_mul_cancel₀ _ d0.ne'
    have e : line b u v s = line (A a) w w' θ := by
      rw [← line_unique (b := b) (u := fun i => u i+r*(v i-u i)) (v := fun i => u i+s'*(v i-u i)) h h' θ0 θ1,
        line_sub, θs, add_sub_cancel]
    have q := flat_sq (A a) w w' ζ θ
    rw [← e, ← h, ← h', ← hz, dist_line, mul_pow, sq_abs] at q
    have q : F s^2 = (1-θ)*F r^2+θ*F s'^2-θ*(1-θ)*((s'-r)^2*L^2) := q
    have g : s = r+θ*(s'-r) := by linarith
    have q' : H s = (1-θ)*H r+θ*H s' := by
      simp only [H]
      rw [q, g]
      ring
    have θ' : (1-θ)*(s'-r) = s'-s := by linarith
    calc (s'-r)*H s = ((1-θ)*(s'-r))*H r+(θ*(s'-r))*H s' := by rw [q']; ring
      _ = _ := by rw [θ', θs]
  -- infinitely many points near the maximum lie in one apartment
  let σ (j : ℕ) : ℝ := s₀-min s₀ (1-s₀)/(j+1)
  have mp : 0 < min s₀ (1-s₀) := lt_min p₀ (sub_pos.mpr p₁)
  have σ1 (j) : σ j < s₀ := sub_lt_self _ (by positivity)
  have σr (j) : s₀-σ j ≤ min s₀ (1-s₀) := by
    simp only [σ, sub_sub_cancel]
    exact div_le_self mp.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have σ0 (j) : 0 ≤ σ j := by linarith [σr j, min_le_left s₀ (1-s₀)]
  have σm : StrictMono σ := fun i j h => by
    simp only [σ]
    refine sub_lt_sub_left (div_lt_div_of_pos_left mp (by positivity) ?_) _
    exact_mod_cast Nat.succ_lt_succ h
  have σl : Filter.Tendsto σ Filter.atTop (nhds s₀) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min s₀ (1-s₀))
    have := (tendsto_const_nhds (x := s₀)).sub this
    simpa [σ, div_eq_mul_inv] using this
  choose a w ζ hw hζ using fun j => cover (σ j) (σ0 j) ((σ1 j).le.trans p₁.le)
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber a
  have inf : (a ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  obtain ⟨i, hi⟩ := inf.nonempty
  obtain ⟨j, hj, ij⟩ := inf.exists_gt i
  have hi : a i = c := hi
  have hj : a j = c := hj
  let β := (H (σ j)-H (σ i))/(σ j-σ i)
  have dij : 0 < σ j-σ i := sub_pos.mpr (σm ij)
  have slope (l : ℕ) (hl : a l = c) (jl : j < l) : H (σ l) = H (σ j)+β*(σ l-σ j) := by
    have h₁ := hw i
    have h₂ := hw l
    have h₃ := hζ l
    rw [hi] at h₁
    rw [hl] at h₂ h₃
    have := affine h₁ h₂ h₃ (σm ij) (σm jl)
    simp only [β]
    field_simp
    linarith
  have fr : ∃ᶠ l in Filter.atTop, H (σ l) = H (σ j)+β*(σ l-σ j) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨l, hl, h⟩ := inf.exists_gt (N+j)
    exact ⟨l, by omega, slope l hl (by omega)⟩
  have lim : H s₀ = H (σ j)+β*(s₀-σ j) := by
    have t : Filter.Tendsto (fun l => H (σ l)-(H (σ j)+β*(σ l-σ j))) Filter.atTop
        (nhds (H s₀-(H (σ j)+β*(s₀-σ j)))) :=
      ((cH.tendsto _).comp σl).sub ((σl.sub_const _).const_mul β |>.const_add _)
    have : H s₀-(H (σ j)+β*(s₀-σ j)) ∈ ({0} : Set ℝ) :=
      isClosed_singleton.mem_of_frequently_of_tendsto (fr.mono fun l hl => by rw [Set.mem_singleton_iff, hl, sub_self]) t
    linarith [Set.mem_singleton_iff.mp this]
  have βpos : 0 < β := by
    have h := below _ (σ0 j) (σ1 j)
    have := σ1 j
    by_contra no
    nlinarith
  -- the slope is too large for the convexity
  have ev : ∀ᶠ l in Filter.atTop, 2*L^2*(s₀-σ l) < β := by
    have t : Filter.Tendsto (fun l => 2*L^2*(s₀-σ l)) Filter.atTop (nhds (2*L^2*(s₀-s₀))) :=
      ((tendsto_const_nhds).sub σl).const_mul _
    rw [sub_self, mul_zero] at t
    exact t.eventually (gt_mem_nhds βpos)
  obtain ⟨l, h₁, h₂⟩ := (fr.and_eventually ev).exists
  obtain ⟨r, hr⟩ : ∃ r, r = s₀-σ l := ⟨_, rfl⟩
  have r0 : 0 < r := by linarith [σ1 l]
  have r1 : r ≤ 1-s₀ := by linarith [σr l, min_le_right s₀ (1-s₀)]
  have h₃ := conv' s₀ r
  rw [show s₀-r = σ l by linarith, e₀] at h₃
  have h₄ : H (s₀+r) ≤ H m := max ⟨by linarith, by linarith⟩
  have h₅ : H (σ l) = H m-β*r := by rw [h₁, ← e₀, lim, hr]; ring
  rw [← hr] at h₂
  have h₆ := mul_lt_mul_of_pos_right h₂ r0
  linarith [show 2*L^2*r^2 = 2*L^2*r*r by ring]

theorem exists_mid [ProperSpace K] (x y : Bld K W n) : ∃ m : Bld K W n,
    (∀ z, dist m z^2 ≤ (dist x z^2+dist y z^2)/2-dist x y^2/4) ∧
      ∀ (b : Basis (Fin n) K W) (u v : Fin n → ℝ), x = pt b u → y = pt b v →
        m = pt b fun i => (u i+v i)/2 := by
  obtain ⟨b, u, v, rfl, rfl⟩ := exists_common x y
  refine ⟨line b u v (1/2), fun z => ?_, fun c u' v' hx hy => ?_⟩
  · linarith [bruhat_tits b u v z (t := 1/2) (by norm_num) (by norm_num)]
  · rw [line_unique hx hy (by norm_num) (by norm_num)]
    unfold line
    congr 1; funext i; ring

instance [ProperSpace K] : Hadamard (Bld K W n) where
  mid x y := (exists_mid x y).choose
  cat x y := (exists_mid x y).choose_spec.1

/-- The midpoint in an apartment. -/
theorem mid_pt [ProperSpace K] (b : Basis (Fin n) K W) (u v : Fin n → ℝ) :
    mid (pt b u) (pt b v) = pt b fun i => (u i+v i)/2 :=
  (exists_mid (pt b u) (pt b v)).choose_spec.2 b u v rfl rfl

/-- Bounded closed sets are compact. -/
instance [ProperSpace K] : ProperSpace (Bld K W n) := by
  rcases isEmpty_or_nonempty (Basis (Fin n) K W) with e | ⟨⟨b⟩⟩
  · refine ⟨fun x r => ?_⟩
    obtain ⟨c, -⟩ := exists_pt x
    exact e.elim c
  refine ProperSpace.of_seq_closedBall (β := ℕ) (l := Filter.atTop) (x := pt b 0) (r := fun k => (k : ℝ))
    tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall fun k => ?_)
  obtain ⟨m, A, hA⟩ := finite_frames b (k : ℝ)
  have cp (a : Fin m) : Continuous fun u : EuclideanSpace ℝ (Fin n) => pt (A a) u.ofLp := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v => le_of_eq ?_).continuous
    rw [dist_pt, NNReal.coe_one, one_mul, EuclideanSpace.dist_eq]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [Real.dist_eq, sq_abs]; ring
  let E (a : Fin m) := (fun u : EuclideanSpace ℝ (Fin n) => pt (A a) u.ofLp) ⁻¹' Metric.closedBall (pt b 0) k
  have cE (a) : IsCompact (E a) := by
    refine Metric.isCompact_of_isClosed_isBounded (Metric.isClosed_closedBall.preimage (cp a)) ?_
    refine Metric.isBounded_iff.mpr ⟨k+k, fun u hu v hv => ?_⟩
    have h := dist_triangle_right (pt (A a) u.ofLp) (pt (A a) v.ofLp) (pt b 0)
    have hu : dist (pt (A a) u.ofLp) (pt b 0) ≤ k := hu
    have hv : dist (pt (A a) v.ofLp) (pt b 0) ≤ k := hv
    refine le_trans (le_of_eq ?_) (h.trans (add_le_add hu hv))
    rw [dist_pt, EuclideanSpace.dist_eq]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [Real.dist_eq, sq_abs]; ring
  have eq : Metric.closedBall (pt b 0) (k : ℝ) =
      ⋃ a, (fun u : EuclideanSpace ℝ (Fin n) => pt (A a) u.ofLp) '' E a := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨fun hx => ?_, fun ⟨a, u, hu, e⟩ => e ▸ hu⟩
    obtain ⟨c, u, e⟩ := exists_pt x
    have hn := near_of b x hx
    rw [show x.val = wnorm c u from congrArg Subtype.val e] at hn
    obtain ⟨a, w, w', h, -⟩ := hA c c u u hn hn
    have e' : x = pt (A a) w := e.trans (pt_eq.mpr h)
    refine ⟨a, WithLp.toLp 2 w, ?_, e'.symm⟩
    change pt (A a) w ∈ Metric.closedBall (pt b 0) (k : ℝ)
    rwa [← e']
  rw [eq]
  exact isCompact_iUnion fun a => (cE a).image (cp a)
end Bld
end HarmonicMaps
