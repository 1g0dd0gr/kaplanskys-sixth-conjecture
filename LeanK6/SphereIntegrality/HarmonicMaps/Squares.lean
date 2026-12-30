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

public import LeanK6.SphereIntegrality.HarmonicMaps.Hub

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The cutoff energy and current at a centre, for all cutoffs

`hub` bounds the divergence of the current by the square of the second
derivatives, uniformly in the cutoff, and gives both divergences for small
cutoffs. -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Lists
variable {η : Type} [Fintype η] [DecidableEq η] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem norm_sq_le (c : η → V) : ‖c‖^2 ≤ sq c := by
  have h : ‖c‖ ≤ √(sq c) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => ‖c i‖^2) (fun i _ => by positivity) (mem_univ i))
  calc ‖c‖^2 ≤ (√(sq c))^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sq c := Real.sq_sqrt (sq_nonneg' c)

theorem ridge_bound {C : ℝ} (h : ∀ c : η → V, ‖fderiv ℝ (fderiv ℝ ridge) c‖ ≤ C) (C0 : 0 ≤ C) (c a b : η → V) :
    |hess ridge c a b| ≤ C*(sq a+sq b) := by
  have l : |hess ridge c a b| ≤ C*‖a‖*‖b‖ := by
    refine ((hess ridge c a).le_opNorm b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((hess ridge c).le_opNorm a).trans (mul_le_mul_of_nonneg_right (h c) (norm_nonneg _))
  refine l.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  have := norm_sq_le a; have := norm_sq_le b
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg' a,sq_nonneg' b]

/-- For a small cutoff the second derivative is the square on lists with the same coincidences. -/
theorem ridge_far {c : η → V} {g : η → η} (h : ∀ i j, g i = g j ↔ c i = c j) : ∀ᶠ s : ℝ in atTop, ∀ a b : η → V,
    (∀ i j, g i = g j → a i = a j) → (∀ i j, g i = g j → b i = b j) → hess ridge (s•c) a b = 2*Coincide.dot η V a b := by
  filter_upwards [ridge_large h] with s hs a b ha hb
  refine (hs a b).trans ?_
  rw [avg_const ha,avg_const hb]
end Lists

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : ℕ}
variable {D : Sheets E} {f : Fin N → Fin D.k} {y : E}

theorem turn_left (v w : E) : ⟪Complex.I•v,w⟫ = -⟪v,Complex.I•w⟫ := by
  have := turn_inner (Complex.I•v) w
  rw [← this,turn_apply,turn_apply,smul_smul,Complex.I_mul_I,neg_one_smul,inner_neg_left]

theorem tl_eq (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (v : E) (i : Fin N) :
    D.tl f y v i = D.dlow f y v i-Complex.I•D.dlow f y (Complex.I•v) i := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_sub_left,turn_left,dlow_eq s,dlow_eq s,Sheets.tl,sharp_inner,sharp_inner,sharp_inner]
  change (D.m (f i) : ℝ)⁻¹*(hess (D.Q (f i)) y v w+hess (D.Q (f i)) y (Complex.I•v) (Complex.I•w)) =
    (D.m (f i) : ℝ)⁻¹*hess (D.Q (f i)) y v w-(-((D.m (f i) : ℝ)⁻¹*hess (D.Q (f i)) y (Complex.I•v) (Complex.I•w)))
  ring

theorem tl_turn (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (v : E) (i : Fin N) : D.tl f y (Complex.I•v) i = Complex.I•D.tl f y v i := by
  have n : D.dlow f y (-v) i = -D.dlow f y v i := by rw [Sheets.dlow,Sheets.dlow,map_neg]; rfl
  rw [tl_eq s,tl_eq s,smul_smul,Complex.I_mul_I,neg_one_smul,n,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,smul_neg]
  abel

/-- The squares of the second derivatives and of their part of type (1,1). -/
def Sheets.hh (D : Sheets E) (f : Fin N → Fin D.k) (y : E) : ℝ := ∑ k, sq (D.dlow f y (bas E k))
def Sheets.tt (D : Sheets E) (f : Fin N → Fin D.k) (y : E) : ℝ := ∑ k, sq (D.tl f y (bas E k))
theorem hh_nonneg : 0 ≤ D.hh f y := sum_nonneg fun _ _ => sq_nonneg' _
theorem tt_nonneg : 0 ≤ D.tt f y := sum_nonneg fun _ _ => sq_nonneg' _

theorem hh_turn : ∑ k, sq (D.dlow f y (Complex.I•bas E k)) = D.hh f y := by
  have := turn_trace ((Coincide.dot (Fin N) E).bilinearComp (fderiv ℝ (D.low f) y) (fderiv ℝ (D.low f) y))
  have e : ∀ v, ((Coincide.dot (Fin N) E).bilinearComp (fderiv ℝ (D.low f) y) (fderiv ℝ (D.low f) y)) v v = sq (D.dlow f y v) := fun v => Coincide.dot_self _
  simp only [e] at this
  exact this

theorem tt_le (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) : D.tt f y ≤ 4*D.hh f y := by
  have a : ∀ v, sq (D.tl f y v) ≤ 2*sq (D.dlow f y v)+2*sq (D.dlow f y (Complex.I•v)) := fun v => by
    simp only [Coincide.sq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [tl_eq s]
    have n : ‖Complex.I•D.dlow f y (Complex.I•v) i‖ = ‖D.dlow f y (Complex.I•v) i‖ := by rw [norm_smul,Complex.norm_I,one_mul]
    have := norm_sub_le (D.dlow f y v i) (Complex.I•D.dlow f y (Complex.I•v) i)
    rw [n] at this
    nlinarith [sq_nonneg (‖D.dlow f y v i‖-‖D.dlow f y (Complex.I•v) i‖),norm_nonneg (D.dlow f y v i-Complex.I•D.dlow f y (Complex.I•v) i)]
  refine (sum_le_sum fun k _ => a (bas E k)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,hh_turn]
  change 2*D.hh f y+_ = _; ring

theorem tt_dot (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) :
    ∑ k, Coincide.dot (Fin N) E (D.dlow f y (bas E k)) (D.tl f y (bas E k)) = 1/2*D.tt f y := by
  have tlin : ∃ T : E →L[ℝ] Fin N → E, ∀ v, T v = D.tl f y v :=
    ⟨ContinuousLinearMap.pi fun i => (sharp E).comp (D.two y (f i)),fun v => rfl⟩
  obtain ⟨T,hT⟩ := tlin
  have r := turn_trace ((Coincide.dot (Fin N) E).bilinearComp (fderiv ℝ (D.low f) y) T)
  have e : ∀ v, ((Coincide.dot (Fin N) E).bilinearComp (fderiv ℝ (D.low f) y) T) v v = Coincide.dot (Fin N) E (D.dlow f y v) (D.tl f y v) := fun v => by
    rw [← hT]; rfl
  simp only [e] at r
  have a : ∀ v, sq (D.tl f y v) = Coincide.dot (Fin N) E (D.dlow f y v) (D.tl f y v)+Coincide.dot (Fin N) E (D.dlow f y (Complex.I•v)) (D.tl f y (Complex.I•v)) := fun v => by
    rw [← Coincide.dot_self,Coincide.dot_apply,Coincide.dot_apply,Coincide.dot_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [tl_turn s]
    nth_rw 1 [tl_eq s]
    rw [inner_sub_left,turn_left]; ring
  rw [Sheets.tt,sum_congr rfl fun k _ => a (bas E k),sum_add_distrib,r]; ring

theorem tt_zero (h : D.tt f y = 0) (pos : ∀ l, 0 < D.m l) (hf : Lab D.m f) (l : Fin D.k) : levi (D.Q l) y = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp ((hf l).symm ▸ pos l)
  have hi := (mem_filter.mp hi).2
  have z : ∀ k, D.two y l (bas E k) = 0 := fun k => by
    have a := sq_zero ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg' _).mp h k (mem_univ k))
    ext w
    have := congrArg (fun c : Fin N → E => ⟪c i,w⟫) a
    beta_reduce at this
    rw [Sheets.tl,sharp_inner,hi,Pi.zero_apply,inner_zero_left] at this
    exact this
  rw [← Sheets.two_mul' (pos l)]
  have : D.two y l = 0 := by
    ext v : 1
    conv_lhs => rw [← (bas E).sum_repr' v,map_sum]
    exact sum_eq_zero fun k _ => by rw [map_smul,z,smul_zero]
  rw [this]; ext v w; simp

/-- The identities at a centre. -/
theorem hub {b : E → E →L[ℝ] E} (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y) (sb : ContDiffAt ℝ ∞ b y) (b1 : b y = 1) (db : fderiv ℝ b y = 0)
    (h : ∀ l, ∀ᶠ z in 𝓝 y, lapl b (D.Q l) z = 0) (inj : Function.Injective fun l => D.wt l y)
    {C C' K M : ℝ} (C0 : 0 ≤ C) (C0' : 0 ≤ C') (hC : ∀ c : Fin N → E, ‖fderiv ℝ (fderiv ℝ ridge) c‖ ≤ C)
    (hC' : ∀ G : Fin N → Fin N → ℝ, ‖fderiv ℝ gr G‖ ≤ C') (hK : ‖∑ k, hess b y (bas E k) (bas E k)‖ ≤ K) (M0 : 0 ≤ M) (hM : ‖D.low f y‖ ≤ M) :
    (∀ δ : ℝ, δ ≠ 0 → |∑ k, fderiv ℝ (fun x => D.cur f δ (b x) x) y (bas E k) (bas E k)| ≤ 5*C*D.hh f y) ∧
    (∀ δ : ℝ, δ ≠ 0 → 0 ≤ ∑ k, hess (fun x => D.enr f δ (b x) x) y (bas E k) (bas E k)+C'*(K*M*M)) ∧
    (∀ᶠ r : ℝ in atTop, D.hh f y ≤ ∑ k, hess (fun x => D.enr f r⁻¹ (b x) x) y (bas E k) (bas E k)+C'*(K*M*M)) ∧
    ∀ᶠ r : ℝ in atTop, ∑ k, fderiv ℝ (fun x => D.cur f r⁻¹ (b x) x) y (bas E k) (bas E k) = 1/2*D.tt f y := by
  have K0 := (norm_nonneg _).trans hK
  have err : ∀ G : Fin N → Fin N → ℝ, |fderiv ℝ gr G (gram (fun i => (∑ k, hess b y (bas E k) (bas E k)) (D.low f y i)) (D.low f y))| ≤ C'*(K*M*M) := fun G => by
    refine ((fderiv ℝ gr G).le_opNorm _).trans (mul_le_mul (hC' G) ?_ (norm_nonneg _) C0')
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have n : ∀ i, ‖D.low f y i‖ ≤ M := fun i => (norm_le_pi_norm _ i).trans hM
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (n j) (norm_nonneg _) (by positivity))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hK (n i) (norm_nonneg _) K0)
  have cls : ∀ i j, repr f i = repr f j ↔ D.low f y i = D.low f y j := fun i j => by
    rw [repr_eq]
    refine ⟨fun e => by rw [Sheets.low,Sheets.low,e],fun e => inj (ContinuousLinearMap.ext fun w => ?_)⟩
    have := congrArg (fun v : E => ⟪v,w⟫) e
    beta_reduce at this
    rwa [Sheets.low,Sheets.low,sharp_inner,sharp_inner] at this
  have c₁ : ∀ v i j, repr f i = repr f j → D.dlow f y v i = D.dlow f y v j := fun v i j e => by
    rw [dlow_eq s,dlow_eq s,(repr_eq f i j).mp e]
  have c₂ : ∀ v i j, repr f i = repr f j → D.tl f y v i = D.tl f y v j := fun v i j e => by
    rw [Sheets.tl,Sheets.tl,(repr_eq f i j).mp e]
  refine ⟨fun δ hδ => ?_,fun δ hδ => ?_,?_,?_⟩
  · rw [cur_div s sb b1 db h hδ,abs_mul]
    have a := (abs_sum_le_sum_abs (fun k => hess ridge (δ⁻¹•D.low f y) (D.dlow f y (bas E k)) (D.tl f y (bas E k))) univ).trans
      (sum_le_sum fun k _ => ridge_bound hC C0 _ _ _)
    rw [← mul_sum,sum_add_distrib] at a
    change _ ≤ C*(D.hh f y+D.tt f y) at a
    have t := tt_le (f := f) s
    have : C*(D.hh f y+D.tt f y) ≤ C*(5*D.hh f y) := mul_le_mul_of_nonneg_left (by linarith) C0
    have q : |(1/2 : ℝ)| = 1/2 := abs_of_pos (by norm_num)
    rw [q]
    have := abs_nonneg (∑ k, hess ridge (δ⁻¹•D.low f y) (D.dlow f y (bas E k)) (D.tl f y (bas E k)))
    linarith
  · rw [enr_lap s sb b1 db h hδ]
    have := (abs_le.mp (err (gram (δ⁻¹•D.low f y) (δ⁻¹•D.low f y)))).1
    have := sum_nonneg fun k (_ : k ∈ univ) => ridge_nonneg (δ⁻¹•D.low f y) (D.dlow f y (bas E k))
    change 0 ≤ ∑ k, hess ridge _ _ _ at this
    linarith
  · filter_upwards [ridge_far cls,eventually_gt_atTop 0] with r hr r0
    rw [enr_lap s sb b1 db h (inv_ne_zero r0.ne'),inv_inv,sum_congr rfl fun k _ => hr _ _ (c₁ (bas E k)) (c₁ (bas E k))]
    have := (abs_le.mp (err (gram (r•D.low f y) (r•D.low f y)))).1
    have := hh_nonneg (D := D) (f := f) (y := y)
    simp_rw [Coincide.dot_self]
    rw [← mul_sum]
    change _ ≤ 2*D.hh f y+_+_
    linarith
  · filter_upwards [ridge_far cls,eventually_gt_atTop 0] with r hr r0
    rw [cur_div s sb b1 db h (inv_ne_zero r0.ne'),inv_inv,sum_congr rfl fun k _ => hr _ _ (c₁ (bas E k)) (c₂ (bas E k)),← mul_sum,tt_dot s]
    ring
end HarmonicMaps
