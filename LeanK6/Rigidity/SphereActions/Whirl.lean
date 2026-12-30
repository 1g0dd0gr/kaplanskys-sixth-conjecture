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

public import LeanK6.Rigidity.SphereActions.Param

@[expose] public section

set_option autoImplicit false

/-! §4.1. The rigid turn of a small cluster of an open sphere, with a
continuous choice of the roots of the differences. Near a stable sphere on
which the cluster is collapsed, all turned spheres are close to it. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

variable {m r : ℕ}

section Over
variable [NeZero r]

/-- Roots of the differences of the marks of a given configuration. -/
def Roots.over (x : Conf m) (w : Fin m → Fin m → ℂ) (symm : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) (pow : ∀ i j, i < j → w i j ^ r = x.val j - x.val i) :
    Roots m r where
  w := w
  symm := symm
  diag := diag
  ne i j h e := by
    rcases lt_or_gt_of_ne h with k | k
    · have := pow i j k
      rw [e,zero_pow (NeZero.ne r)] at this
      exact h (x.property (sub_eq_zero.mp this.symm)).symm
    · have := pow j i k
      rw [symm j i,e,zero_pow (NeZero.ne r)] at this
      exact h (x.property (sub_eq_zero.mp this.symm))
  add i k j h₁ h₂ := by
    have key (i j : Fin m) (h : i ≤ j) : w i j ^ r = x.val j - x.val i := by
      rcases h.eq_or_lt with rfl | h
      · rw [diag,zero_pow (NeZero.ne r),sub_self]
      · exact pow i j h
    rw [key i k h₁,key k j h₂,key i j (h₁.trans h₂)]
    ring

theorem Roots.over_conf (x : Conf m) (w : Fin m → Fin m → ℂ) (symm : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) (pow : ∀ i j, i < j → w i j ^ r = x.val j - x.val i) :
    Same (Roots.over x w symm diag pow).conf x := by
  have key (i j : Fin m) (h : i < j) :
      (Roots.over x w symm diag pow).conf.val j - (Roots.over x w symm diag pow).conf.val i =
        x.val j - x.val i := by
    rw [Roots.conf_sub _ h.le]
    exact pow i j h
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · rw [h,sub_self,sub_self]
  · rw [← neg_sub,key j i h,neg_sub]

theorem Roots.conf_norm (u : Roots m r) (i j : Fin m) :
    ‖u.conf.val j - u.conf.val i‖ = ‖u.w i j‖ ^ r := by
  rcases le_total i j with h | h
  · rw [u.conf_sub h,norm_pow]
  · rw [norm_sub_rev,u.conf_sub h,norm_pow,u.symm]

end Over

section Dilate

/-- Multiplication by a number on the Riemann sphere. -/
def dilate (c : ℂ) (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim OnePoint.infty fun z => ((c*z : ℂ) : OnePoint ℂ)

theorem dilate_coe (c z : ℂ) : dilate c (z : OnePoint ℂ) = ((c*z : ℂ) : OnePoint ℂ) := rfl

theorem dilate_infty (c : ℂ) : dilate c OnePoint.infty = OnePoint.infty := rfl

theorem dilate_one (x : OnePoint ℂ) : dilate 1 x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rw [dilate_coe,one_mul]

/-- The neighborhoods of infinity contain the outside of a disk. -/
theorem far_mem {N : Set (OnePoint ℂ)} (hN : N ∈ 𝓝 (OnePoint.infty : OnePoint ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → (z : OnePoint ℂ) ∈ N := by
  obtain ⟨K,⟨-,hK⟩,sub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hN
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨max R 1,lt_max_of_lt_right one_pos,fun z hz => sub (Or.inl ⟨z,fun h => ?_,rfl⟩)⟩
  exact absurd (hR z h) (not_le.mpr ((le_max_left _ _).trans_lt hz))

theorem far_eventually (R : ℝ) : ∀ᶠ x : OnePoint ℂ in 𝓝 OnePoint.infty,
    ∀ z : ℂ, x = z → R < ‖z‖ := by
  refine OnePoint.hasBasis_nhds_infty.mem_iff.mpr ⟨Metric.closedBall 0 R,
    ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩,?_⟩
  rintro x (⟨w,hw,rfl⟩ | h) z e
  · rw [← OnePoint.coe_injective e]
    rw [Set.mem_compl_iff,mem_closedBall_zero_iff,not_le] at hw
    exact hw
  · rw [Set.mem_singleton_iff.mp h] at e
    exact absurd e.symm (OnePoint.coe_ne_infty z)

theorem close_eventually {p : ℂ → Prop} {z₀ : ℂ} (h : ∀ᶠ z in 𝓝 z₀, p z) :
    ∀ᶠ x : OnePoint ℂ in 𝓝 (z₀ : OnePoint ℂ), ∃ z : ℂ, x = z ∧ p z := by
  rw [OnePoint.nhds_coe_eq,eventually_map]
  filter_upwards [h] with z hz
  exact ⟨z,rfl,hz⟩

/-- Numbers close to one move the points of the sphere by little. -/
theorem dilate_near {x : OnePoint ℂ} {N : Set (OnePoint ℂ)} (hN : N ∈ 𝓝 x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x' in 𝓝 x, ∀ c : ℂ, ‖c-1‖ < δ → dilate c x' ∈ N := by
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨R,hR,far⟩ := far_mem hN
    refine ⟨1/2,by norm_num,?_⟩
    filter_upwards [hN,far_eventually (2*R)] with x' h₁ h₂ c hc
    induction x' using OnePoint.rec with
    | infty => exact h₁
    | coe z =>
      refine far _ ?_
      have a := h₂ z rfl
      have b : 1/2 < ‖c‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1-c)
        rw [sub_sub_cancel,norm_one,norm_sub_rev] at this
        linarith
      rw [norm_mul]
      nlinarith
  | coe z₀ =>
    have t : Tendsto (fun p : ℂ × ℂ => ((p.1*p.2 : ℂ) : OnePoint ℂ)) (𝓝 (1,z₀))
        (𝓝 (z₀ : OnePoint ℂ)) := by
      have := ((OnePoint.continuous_coe (X := ℂ)).comp (continuous_mul (M := ℂ))).tendsto (1,z₀)
      change Tendsto _ _ (𝓝 ((1*z₀ : ℂ) : OnePoint ℂ)) at this
      rwa [one_mul] at this
    obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp (t hN)
    obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp hA
    refine ⟨δ,hδ,?_⟩
    filter_upwards [close_eventually (p := fun z => z ∈ B) hB] with x' h c hc
    obtain ⟨z,rfl,hz⟩ := h
    exact sub (Set.mk_mem_prod (ball (mem_ball_iff_norm.mpr hc)) hz)

/-- Bounded numbers keep the points near zero or infinity there. -/
theorem dilate_ends {x : OnePoint ℂ} (hx : x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty)
    {N : Set (OnePoint ℂ)} (hN : N ∈ 𝓝 x) :
    ∀ᶠ x' in 𝓝 x, ∀ c : ℂ, 1/2 ≤ ‖c‖ → ‖c‖ ≤ 2 → dilate c x' ∈ N := by
  rcases hx with rfl | rfl
  · have hN' : (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' N ∈ 𝓝 (0 : ℂ) :=
      (OnePoint.continuous_coe (X := ℂ)).continuousAt.preimage_mem_nhds hN
    obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp hN'
    filter_upwards [close_eventually (p := fun z => ‖z‖ < ε/2) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hε)] with z hz
      exact mem_ball_zero_iff.mp hz)] with x' h c _ hc
    obtain ⟨z,rfl,hz⟩ := h
    refine ball (mem_ball_zero_iff.mpr ?_)
    rw [norm_mul]
    nlinarith [norm_nonneg z,norm_nonneg c]
  · obtain ⟨R,hR,far⟩ := far_mem hN
    filter_upwards [hN,far_eventually (2*R)] with x' h₁ h₂ c hc _
    induction x' using OnePoint.rec with
    | infty => exact h₁
    | coe z =>
      refine far _ ?_
      have a := h₂ z rfl
      rw [norm_mul]
      nlinarith

end Dilate

section Turn
variable [NeZero r]

/-- The distances of the marks of the cluster from c are small. -/
def Tight (u : Roots m r) (c : ℂ) (I : Set (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ j ∉ I, 2 * ‖u.conf.val i - c‖ < ‖u.conf.val j - u.conf.val i‖

variable {u : Roots m r} {c : ℂ} {I : Set (Fin m)}

theorem Tight.isolated (h : Tight u c I) : Isolated u.conf c I := by
  intro i hi j hj
  have a := h i hi j hj
  have b := norm_sub_le (u.conf.val j - c) (u.conf.val i - c)
  rw [sub_sub_sub_cancel_right] at b
  linarith

/-- The change of the difference of two marks. -/
def drift (h : Tight u c I) (θ : ℝ) (i j : Fin m) : ℂ :=
  ((spin u.conf h.isolated θ).val j - (spin u.conf h.isolated θ).val i) /
    (u.conf.val j - u.conf.val i)

theorem drift_symm (h : Tight u c I) (θ : ℝ) (i j : Fin m) : drift h θ i j = drift h θ j i := by
  rw [drift,drift,← neg_sub ((spin _ _ _).val i),← neg_sub (u.conf.val i),neg_div_neg_eq]

theorem drift_mixed (h : Tight u c I) (θ : ℝ) {i j : Fin m} (hi : i ∈ I) (hj : j ∉ I) :
    ‖drift h θ i j - 1‖ ≤ 2 * (‖u.conf.val i - c‖ / ‖u.conf.val j - u.conf.val i‖) := by
  have ne : u.conf.val j - u.conf.val i ≠ 0 :=
    sub_ne_zero.mpr fun e => hj (u.conf.property e ▸ hi)
  have e : drift h θ i j - 1 =
      ((u.conf.val i - c) - spinBy θ (u.conf.val i - c)) / (u.conf.val j - u.conf.val i) := by
    rw [drift,spin_in _ _ hi,spin_out _ _ hj,div_sub_one ne]
    congr 1
    ring
  rw [e,norm_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_spinBy]
  ring

theorem drift_out (h : Tight u c I) (θ : ℝ) {i j : Fin m} (hi : i ∉ I) (hj : j ∉ I)
    (ne : i ≠ j) : drift h θ i j = 1 := by
  rw [drift,spin_out _ _ hi,spin_out _ _ hj]
  exact div_self (sub_ne_zero.mpr fun e => ne (u.conf.property e).symm)

/-- The differences which do not lie inside the cluster change by little. -/
theorem drift_near (h : Tight u c I) (θ : ℝ) {i j : Fin m} (hij : ¬ (i ∈ I ∧ j ∈ I))
    (ne : i ≠ j) : ‖drift h θ i j - 1‖ < 1 := by
  have key {i j : Fin m} (hi : i ∈ I) (hj : j ∉ I) : ‖drift h θ i j - 1‖ < 1 := by
    refine (drift_mixed h θ hi hj).trans_lt ?_
    have a := h i hi j hj
    have p : 0 < ‖u.conf.val j - u.conf.val i‖ :=
      (mul_nonneg two_pos.le (norm_nonneg _)).trans_lt a
    rw [← mul_div_assoc,div_lt_one p]
    exact a
  by_cases hi : i ∈ I
  · exact key hi fun hj => hij ⟨hi,hj⟩
  · by_cases hj : j ∈ I
    · rw [drift_symm]
      exact key hj hi
    · rw [drift_out h θ hi hj ne,sub_self,norm_zero]
      exact one_pos

theorem slit_near {z : ℂ} (h : ‖z-1‖ < 1) : z ∈ Complex.slitPlane := by
  left
  have := (Complex.abs_re_le_norm (z-1)).trans_lt h
  rw [Complex.sub_re,Complex.one_re] at this
  linarith [(abs_lt.mp this).1]

/-- The factor of the root of a difference. -/
def bend (h : Tight u c I) (θ : ℝ) (i j : Fin m) : ℂ :=
  if i ∈ I ∧ j ∈ I then Complex.exp (((θ/r : ℝ) : ℂ) * Complex.I) else
    Complex.exp (Complex.log (drift h θ i j) / r)

theorem bend_ne (h : Tight u c I) (θ : ℝ) (i j : Fin m) : bend h θ i j ≠ 0 := by
  unfold bend
  split_ifs <;> exact Complex.exp_ne_zero _

theorem bend_symm (h : Tight u c I) (θ : ℝ) (i j : Fin m) : bend h θ i j = bend h θ j i := by
  rw [bend,bend,drift_symm]
  exact if_congr and_comm rfl rfl

theorem bend_pow (h : Tight u c I) (θ : ℝ) {i j : Fin m} (ne : i ≠ j) :
    bend h θ i j ^ r * (u.conf.val j - u.conf.val i) =
      (spin u.conf h.isolated θ).val j - (spin u.conf h.isolated θ).val i := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have nz : u.conf.val j - u.conf.val i ≠ 0 :=
    sub_ne_zero.mpr fun e => ne (u.conf.property e).symm
  unfold bend
  split_ifs with hij
  · rw [spin_sub h.isolated hij.1 hij.2,spinBy,← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp
  · have d : drift h θ i j ≠ 0 := Complex.slitPlane_ne_zero (slit_near (drift_near h θ hij ne))
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hr,Complex.exp_log d,drift,div_mul_cancel₀ _ nz]

/-- The open sphere with a turned cluster. -/
def whirl (h : Tight u c I) (θ : ℝ) : Roots m r :=
  Roots.over (spin u.conf h.isolated θ) (fun i j => bend h θ i j * u.w i j)
    (fun i j => by rw [bend_symm,u.symm]) (fun i => by rw [u.diag,mul_zero])
    fun i j hij => by rw [mul_pow,← u.conf_sub hij.le,bend_pow h θ hij.ne]

theorem whirl_w (h : Tight u c I) (θ : ℝ) (i j : Fin m) :
    (whirl h θ).w i j = bend h θ i j * u.w i j := rfl

theorem whirl_conf (h : Tight u c I) (θ : ℝ) :
    Same (whirl h θ).conf (spin u.conf h.isolated θ) := Roots.over_conf _ _ _ _ _

theorem whirl_zero (h : Tight u c I) : whirl h 0 = u := by
  refine Roots.ext fun i j => ?_
  rw [whirl_w]
  by_cases e : i = j
  · rw [e,u.diag,mul_zero]
  have nz : u.conf.val j - u.conf.val i ≠ 0 :=
    sub_ne_zero.mpr fun q => e (u.conf.property q).symm
  have one : bend h 0 i j = 1 := by
    unfold bend
    split_ifs
    · rw [zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
    · rw [drift,spin_zero,div_self nz,Complex.log_one,zero_div,Complex.exp_zero]
  rw [one,one_mul]

theorem whirl_continuous (h : Tight u c I) : Continuous (whirl h) := by
  refine Roots.continuous_of fun i j => ?_
  change Continuous fun θ => bend h θ i j * u.w i j
  by_cases e : i = j
  · subst e
    simp only [u.diag,mul_zero]
    exact continuous_const
  refine Continuous.mul ?_ continuous_const
  unfold bend
  by_cases hij : i ∈ I ∧ j ∈ I
  · simp only [ite_eq_left hij]
    fun_prop
  · simp only [ite_eq_right hij]
    have c₁ (k : Fin m) : Continuous fun θ => (spin u.conf h.isolated θ).val k :=
      (continuous_apply k).comp (continuous_subtypeVal.comp (spin_continuous h.isolated))
    refine Complex.continuous_exp.comp (Continuous.div_const (Continuous.clog ?_ fun θ =>
      slit_near (drift_near h θ hij e)) _)
    exact ((c₁ j).sub (c₁ i)).div_const _

theorem whirl_ratio (h : Tight u c I) (θ : ℝ) (i j k : Fin m) :
    (whirl h θ).ratio i j k = dilate (bend h θ i j / bend h θ i k) (u.ratio i j k) := by
  change ((_ / _ : ℂ) : OnePoint ℂ) = dilate _ ((_ / _ : ℂ) : OnePoint ℂ)
  rw [dilate_coe,whirl_w,whirl_w,mul_div_mul_comm]

end Turn

section Limit
variable [NeZero r]

/-- The marks of the cluster have one common position. -/
def Collapsed (y : Stable m r) (I : Set (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ k ∉ I, y.val i j k = ((0 : ℂ) : OnePoint ℂ)

theorem ratio_stalk (y : Stable m r) (i j k : Fin m) :
    Tendsto (fun u : Roots m r => u.ratio i j k) (stalk y) (𝓝 (y.val i j k)) :=
  ((coord_continuous i j k).tendsto y).comp (tendsto_comap (f := Roots.toStable))

theorem stable_eq {y : Stable m r} {i j k : Fin m} {x : OnePoint ℂ}
    (h : ∀ u : Roots m r, u.ratio i j k = x) : y.val i j k = x := by
  have t := ratio_stalk y i j k
  simp only [h] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

theorem stable_self (y : Stable m r) (i j : Fin m) : y.val i j i = ((0 : ℂ) : OnePoint ℂ) :=
  stable_eq fun u => by
    change ((_ / _ : ℂ) : OnePoint ℂ) = _
    rw [u.diag,div_zero]

theorem stable_zero (y : Stable m r) (i k : Fin m) : y.val i i k = ((0 : ℂ) : OnePoint ℂ) :=
  stable_eq fun u => by
    change ((_ / _ : ℂ) : OnePoint ℂ) = _
    rw [u.diag,zero_div]

variable {y : Stable m r} {I : Set (Fin m)}

theorem Collapsed.far (h : Collapsed y I) {i j k : Fin m} (hi : i ∈ I) (hk : k ∈ I) (hj : j ∉ I)
    (ne : i ≠ k) : y.val i j k = OnePoint.infty := by
  by_contra q
  have ne' : i ≠ j := fun e => hj (e ▸ hi)
  have a := (value_continuousAt q).tendsto.comp (ratio_stalk y i j k)
  have b := (value_continuousAt (x := y.val i k j) (by
    rw [h i hi k hk j hj]
    exact OnePoint.coe_ne_infty _)).tendsto.comp (ratio_stalk y i k j)
  rw [h i hi k hk j hj,value_coe] at b
  have t := a.mul b
  rw [mul_zero] at t
  have e : (fun u : Roots m r => (value ∘ fun u : Roots m r => u.ratio i j k) u *
      (value ∘ fun u : Roots m r => u.ratio i k j) u) = fun _ => 1 := by
    funext u
    change (u.w i j / u.w i k) * (u.w i k / u.w i j) = 1
    rw [div_mul_div_cancel₀ (u.ne i k ne),div_self (u.ne i j ne')]
  rw [e] at t
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)

theorem Collapsed.small (h : Collapsed y I) {i₀ : Fin m} (h₀ : i₀ ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : Roots m r in stalk y, ∀ i ∈ I, ∀ j ∉ I, ‖u.w i i₀‖ < ε * ‖u.w i j‖ := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i ∈ I
  · refine Eventually.mono (eventually_all.mpr fun j => ?_) fun u (hu : ∀ j, j ∉ I → _) _ => hu
    by_cases hj : j ∈ I
    · exact Eventually.of_forall fun u q => absurd hj q
    have t := ratio_stalk y i i₀ j
    rw [h i hi i₀ h₀ j hj] at t
    have b : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ε := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
      exact mem_ball_zero_iff.mp hz
    filter_upwards [t.eventually (close_eventually b)] with u hu _
    obtain ⟨z,e,hz⟩ := hu
    have e' : u.w i i₀ / u.w i j = z := OnePoint.coe_injective e
    have p : 0 < ‖u.w i j‖ := norm_pos_iff.mpr (u.ne i j fun e => hj (e ▸ hi))
    rw [← e',norm_div,div_lt_iff₀ p] at hz
    exact hz
  · exact Eventually.of_forall fun u q => absurd q hi

theorem Collapsed.bend (h : Collapsed y I) {i₀ : Fin m} (h₀ : i₀ ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : Roots m r in stalk y, ∃ t : Tight u (u.conf.val i₀) I,
      ∀ θ i j, ¬ (i ∈ I ∧ j ∈ I) → ‖bend t θ i j - 1‖ < ε := by
  have cont : Tendsto (fun z : ℂ => Complex.exp (Complex.log z / r)) (𝓝 1) (𝓝 1) := by
    have c : ContinuousAt (fun z : ℂ => Complex.exp (Complex.log z / r)) 1 :=
      Complex.continuous_exp.continuousAt.comp
        ((continuousAt_clog Complex.one_mem_slitPlane).div_const _)
    have := c.tendsto
    rwa [Complex.log_one,zero_div,Complex.exp_zero] at this
  obtain ⟨η,hη,ball⟩ := Metric.mem_nhds_iff.mp (cont (Metric.ball_mem_nhds 1 hε))
  let δ := min (1/4) (η/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have δ₁ : δ ≤ 1/4 := min_le_left _ _
  have δ₂ : δ ≤ η/4 := min_le_right _ _
  filter_upwards [h.small h₀ hδ] with u hu
  have pow (i : Fin m) (hi : i ∈ I) (j : Fin m) (hj : j ∉ I) :
      ‖u.conf.val i - u.conf.val i₀‖ ≤ δ * ‖u.conf.val j - u.conf.val i‖ := by
    rw [u.conf_norm,u.conf_norm,u.symm i₀ i]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hu i hi j hj).le r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hδ.le (δ₁.trans (by norm_num)) (NeZero.ne r)) (by positivity)
  have dist (i : Fin m) (hi : i ∈ I) (j : Fin m) (hj : j ∉ I) :
      0 < ‖u.conf.val j - u.conf.val i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hj (u.conf.property e ▸ hi))
  have t : Tight u (u.conf.val i₀) I := by
    intro i hi j hj
    have a := pow i hi j hj
    have b := dist i hi j hj
    nlinarith
  refine ⟨t,fun θ i j hij => ?_⟩
  have key {i j : Fin m} (hi : i ∈ I) (hj : j ∉ I) : ‖drift t θ i j - 1‖ < η := by
    refine (drift_mixed t θ hi hj).trans_lt ?_
    have b := dist i hi j hj
    have a := (div_le_iff₀ b).mpr (pow i hi j hj)
    linarith
  have near {z : ℂ} (hz : ‖z-1‖ < η) : ‖Complex.exp (Complex.log z / r) - 1‖ < ε := by
    have := ball (mem_ball_iff_norm.mpr hz)
    exact mem_ball_iff_norm.mp this
  change ‖(if i ∈ I ∧ j ∈ I then _ else _) - 1‖ < ε
  rw [ite_eq_right hij]
  by_cases hi : i ∈ I
  · exact near (key hi fun hj => hij ⟨hi,hj⟩)
  by_cases hj : j ∈ I
  · rw [drift_symm]
    exact near (key hj hi)
  by_cases e : i = j
  · rw [e,drift,sub_self,sub_self,div_zero,Complex.log_zero,zero_div,Complex.exp_zero,sub_self,
      norm_zero]
    exact hε
  · rw [drift_out t θ hi hj e,Complex.log_one,zero_div,Complex.exp_zero,sub_self,norm_zero]
    exact hε

/-- A neighborhood is determined by finitely many ratios. -/
theorem stable_basis {N : Set (Stable m r)} (hN : N ∈ 𝓝 y) :
    ∃ M : Fin m → Fin m → Fin m → Set (OnePoint ℂ), (∀ i j k, M i j k ∈ 𝓝 (y.val i j k)) ∧
      ∀ y' : Stable m r, (∀ i j k, y'.val i j k ∈ M i j k) → y' ∈ N := by
  obtain ⟨N₁,h₁,s₁⟩ := mem_nhds_subtype _ _ _ |>.mp hN
  rw [nhds_pi] at h₁
  obtain ⟨J,N₂,h₂,s₂⟩ := Filter.mem_pi'.mp h₁
  have h₃ (i : Fin m) := h₂ i
  simp only [nhds_pi] at h₃
  choose F₃ N₃ h₃ s₃ using fun i => Filter.mem_pi'.mp (h₃ i)
  choose F₄ N₄ h₄ s₄ using fun i j => Filter.mem_pi'.mp (h₃ i j)
  refine ⟨N₄,h₄,fun y' h => s₁ (s₂ fun i _ => s₃ i fun j _ => s₄ i j fun k _ => h i j k)⟩

/-- Near a stable sphere with a collapsed cluster the turned spheres are close to it. -/
theorem Collapsed.whirl (h : Collapsed y I) {i₀ : Fin m} (h₀ : i₀ ∈ I) {N : Set (Stable m r)}
    (hN : N ∈ 𝓝 y) : ∀ᶠ u : Roots m r in stalk y, ∃ t : Tight u (u.conf.val i₀) I,
      ∀ θ, (whirl t θ).toStable ∈ N := by
  obtain ⟨M,hM,sub⟩ := stable_basis hN
  choose δ hδ near using fun i j k => dilate_near (hM i j k)
  obtain ⟨ε,hε,small,le⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ i j k, 4*ε ≤ δ i j k := by
    have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j k, 4*ε ≤ δ i j k := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < δ i j k / 4 by linarith [hδ i j k]))]
        with ε hε
      have : ε < δ i j k / 4 := hε
      linarith
    have ev₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1/4 := nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
    obtain ⟨ε,⟨a,b⟩,c⟩ := ((ev.and ev₁).and self_mem_nhdsWithin).exists
    exact ⟨ε,c,b,a⟩
  have all : ∀ᶠ u : Roots m r in stalk y, ∀ i j k,
      (∀ c : ℂ, ‖c-1‖ < δ i j k → dilate c (u.ratio i j k) ∈ M i j k) ∧
      ((y.val i j k = ((0 : ℂ) : OnePoint ℂ) ∨ y.val i j k = OnePoint.infty) →
        ∀ c : ℂ, 1/2 ≤ ‖c‖ → ‖c‖ ≤ 2 → dilate c (u.ratio i j k) ∈ M i j k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    refine ((ratio_stalk y i j k).eventually (near i j k)).and ?_
    by_cases e : y.val i j k = ((0 : ℂ) : OnePoint ℂ) ∨ y.val i j k = OnePoint.infty
    · filter_upwards [(ratio_stalk y i j k).eventually (dilate_ends e (hM i j k))] with u hu _
      exact hu
    · exact Eventually.of_forall fun u q => absurd q e
  filter_upwards [h.bend h₀ hε,all] with u hu hall
  obtain ⟨t,ht⟩ := hu
  refine ⟨t,fun θ => sub _ fun i j k => ?_⟩
  change (Spheres.whirl t θ).ratio i j k ∈ _
  rw [whirl_ratio]
  -- the size of the factors
  have norm_in {i j : Fin m} (hi : i ∈ I ∧ j ∈ I) : ‖Spheres.bend t θ i j‖ = 1 := by
    rw [Spheres.bend,ite_eq_left hi]
    exact Complex.norm_exp_ofReal_mul_I _
  have norm_out {i j : Fin m} (hi : ¬ (i ∈ I ∧ j ∈ I)) :
      1-ε ≤ ‖Spheres.bend t θ i j‖ ∧ ‖Spheres.bend t θ i j‖ ≤ 1+ε := by
    have a := ht θ i j hi
    have b := abs_norm_sub_norm_le (Spheres.bend t θ i j) 1
    rw [norm_one] at b
    obtain ⟨c,d⟩ := abs_le.mp (b.trans a.le)
    exact ⟨by linarith,by linarith⟩
  have norm_all (i j : Fin m) : 1-ε ≤ ‖Spheres.bend t θ i j‖ ∧ ‖Spheres.bend t θ i j‖ ≤ 1+ε := by
    by_cases hi : i ∈ I ∧ j ∈ I
    · rw [norm_in hi]
      exact ⟨by linarith,by linarith⟩
    · exact norm_out hi
  have ends (e : y.val i j k = ((0 : ℂ) : OnePoint ℂ) ∨ y.val i j k = OnePoint.infty) :
      dilate (Spheres.bend t θ i j / Spheres.bend t θ i k) (u.ratio i j k) ∈ M i j k := by
    obtain ⟨a₁,a₂⟩ := norm_all i j
    obtain ⟨b₁,b₂⟩ := norm_all i k
    have p : 0 < ‖Spheres.bend t θ i k‖ := by linarith
    refine (hall i j k).2 e _ ?_ ?_
    · rw [norm_div,le_div_iff₀ p]
      linarith
    · rw [norm_div,div_le_iff₀ p]
      linarith
  by_cases hj : i ∈ I ∧ j ∈ I
  · by_cases hk : k ∈ I
    · have e : Spheres.bend t θ i j / Spheres.bend t θ i k = 1 := by
        rw [Spheres.bend,Spheres.bend,ite_eq_left hj,ite_eq_left ⟨hj.1,hk⟩]
        exact div_self (Complex.exp_ne_zero _)
      rw [e]
      exact (hall i j k).1 1 (by rw [sub_self,norm_zero]; exact hδ i j k)
    · exact ends (Or.inl (h i hj.1 j hj.2 k hk))
  · by_cases hk : i ∈ I ∧ k ∈ I
    · by_cases e : i = k
      · refine ends (Or.inl ?_)
        rw [← e]
        exact stable_self y i j
      · exact ends (Or.inr (h.far hk.1 hk.2 (fun q => hj ⟨hk.1,q⟩) e))
    · refine (hall i j k).1 _ ?_
      have a := ht θ i j hj
      have b := ht θ i k hk
      obtain ⟨b₁,-⟩ := norm_all i k
      have p : 0 < ‖Spheres.bend t θ i k‖ := by linarith
      rw [div_sub_one (bend_ne t θ i k),norm_div,div_lt_iff₀ p]
      have c := norm_sub_le (Spheres.bend t θ i j - 1) (Spheres.bend t θ i k - 1)
      rw [sub_sub_sub_cancel_right] at c
      have d := le i j k
      have : δ i j k * (3/4) ≤ δ i j k * ‖Spheres.bend t θ i k‖ :=
        mul_le_mul_of_nonneg_left (by linarith) (hδ i j k).le
      linarith

end Limit

end LeanK6.PeriodMaps.Spheres
end
