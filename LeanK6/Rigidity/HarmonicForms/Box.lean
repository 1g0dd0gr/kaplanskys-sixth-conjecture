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

public import LeanK6.Rigidity.HarmonicForms.Primitive

@[expose] public section

set_option autoImplicit false

/-! §4.1. The inhomogeneous harmonic equation. It has a solution when the
products of the right side with all invariant vectors are divergences. The
argument is the one for the primitives of cocycles: solutions of the
equation with a small constant are bounded, or their directions converge
to an invariant vector. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

/-- The difference of two one-forms. -/
def OneForm.sub (Y Z : K.OneForm) : K.OneForm where
  val p x := Y.val p x-Z.val p x
  smooth p := (Y.smooth p).sub (Z.smooth p)
  law p q g y hy φ hφ hp e := by
    rw [Y.law p q g y hy φ hφ hp e,Z.law p q g y hy φ hφ hp e]
    exact (ContinuousLinearMap.sub_comp _ _ _).symm

theorem OneForm.sub_div (Y Z : K.OneForm) (p : X) : (Y.sub Z).div p = Y.div p-Z.div p := by
  have h0 : (0 : K.E) ∈ ball 0 (K.r p) := mem_ball_self (K.pos p)
  have d : ∀ Y : K.OneForm, DifferentiableAt ℝ (Y.val p) 0 := fun Y =>
    ((Y.smooth p).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  rw [OneForm.div,OneForm.div,OneForm.div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change fderiv ℝ (fun x => Y.val p x-Z.val p x) 0 _ _ = _
  rw [fderiv_fun_sub (d Y) (d Z)]; rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P)

open Form Net

/-- The inhomogeneous harmonic equation. -/
theorem Metric.exists_box [Nonempty X] (hM : M.Flat) {f : X → E} (sf : K.Smooth f)
    (ef : ∀ g p, f (g • p) = P.ρ g (f p)) (hf : ∀ a, (∀ g, P.ρ g a = a) → ∃ Y : K.OneForm,
      ∀ p, Y.div p = ⟪op (M.H p) a,f p⟫) : ∃ v : X → E, K.Smooth v ∧
        (∀ g p, v (g • p) = P.ρ g (v p)) ∧ ∀ p, M.box v p = f p := by
  obtain ⟨s⟩ := K.exists_scale
  let F : s.net.sect P.ρ := ⟨f,s.mem_sect.mpr ⟨sf,ef⟩⟩
  have low := M.drift_low s
  let ε : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have ε1 : ∀ n, |ε n| ≤ 1 := fun n => by
    rw [abs_of_pos (ε0 n)]
    exact (div_le_one (by positivity)).mpr (by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                               linarith)
  choose u hu using fun n => M.surj s hM (ε0 n) F
  have eq : ∀ n, (s.net.Lap P.ρ+M.drift s) (u n) = ε n • u n+F := fun n => by
    rw [M.lap_drift,← hu n]
    change M.boxL s (u n) = ε n • u n+(M.boxL s (u n)+(-ε n) • u n)
    module
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have at' : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  by_cases b : ∃ M₀, ∀ n, ∃ m ≥ n, s.net.nm P.ρ 0 (u m) ≤ M₀
  · obtain ⟨M₀,hM₀⟩ := b
    choose m hm bm using hM₀
    have tm : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
    obtain ⟨v,-,ev⟩ := limit_eq low 𝒰 (u := fun n => u (m n)) (f := fun _ => F)
      (ε := fun n => ε (m n)) (f₀ := F) (B := fun k => s.net.nm P.ρ k F) (fun n => ε1 _)
      ((lim.comp tm).mono_left at') (fun n => eq _) bm (fun _ _ => le_rfl) (by
        simp only [sub_self,map_zero]; exact tendsto_const_nhds)
    refine ⟨v.1,(s.affine v).smooth,v.2.2,fun p => ?_⟩
    rw [M.lap_drift] at ev
    exact congrArg (fun w : s.net.sect P.ρ => w.1 p) ev
  · exfalso
    push Not at b
    choose n hn using b
    let m : ℕ → ℕ := fun j => max (n ((j : ℝ)+1)) j
    let r : ℕ → ℝ := fun j => s.net.nm P.ρ 0 (u (m j))
    have hr : ∀ j : ℕ, (j : ℝ)+1 < r j := fun j => hn _ _ (le_max_left _ _)
    have r0 : ∀ j, 0 < r j := fun j => lt_trans (by positivity) (hr j)
    have tm : Tendsto m atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
    let w : ℕ → s.net.sect P.ρ := fun j => (r j)⁻¹ • u (m j)
    have nw : ∀ j, s.net.nm P.ρ 0 (w j) = 1 := fun j => by
      change s.net.nm P.ρ 0 ((r j)⁻¹ • u (m j)) = 1
      rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (r0 j))]
      exact inv_mul_cancel₀ (r0 j).ne'
    have ri : ∀ j, (r j)⁻¹ ≤ ε j := fun j => by
      change (r j)⁻¹ ≤ 1/((j : ℝ)+1)
      rw [one_div]; exact inv_anti₀ (by positivity) (hr j).le
    have small : ∀ j k, s.net.nm P.ρ k ((r j)⁻¹ • F) ≤ ε j*s.net.nm P.ρ k F := fun j k => by
      rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (r0 j))]
      exact mul_le_mul_of_nonneg_right (ri j) (apply_nonneg _ _)
    obtain ⟨v,hv,ev⟩ := limit_eq low 𝒰 (u := w) (f := fun j => (r j)⁻¹ • F)
      (ε := fun j => ε (m j)) (f₀ := 0) (M := 1) (B := fun k => s.net.nm P.ρ k F)
      (fun j => ε1 _) ((lim.comp tm).mono_left at') (fun j => by
        change (s.net.Lap P.ρ+M.drift s) ((r j)⁻¹ • u (m j)) = ε (m j) • (r j)⁻¹ • u (m j)+_
        rw [map_smul,eq,smul_add,smul_comm]) (fun j => (nw j).le) (fun j k => (small j k).trans
          (mul_le_of_le_one_left (apply_nonneg _ _) ((le_abs_self _).trans (ε1 j)))) (by
        refine squeeze_zero (fun _ => apply_nonneg _ _) (fun j => ?_)
          (((lim.mul_const (s.net.nm P.ρ 0 F)).mono_left at').trans (by rw [zero_mul]))
        rw [sub_zero]; exact small j 0)
    have sv := s.affine v
    have bv : ∀ p, M.box v.1 p = 0 := fun p => by
      rw [M.lap_drift] at ev
      exact congrArg (fun w : s.net.sect P.ρ => w.1 p) ev
    obtain ⟨p₀⟩ := ‹Nonempty X›
    set a := v.1 p₀ with ha
    have const : ∀ p, v.1 p = a := fun p => M.rigid sv.smooth v.2.2 bv p p₀
    have inv : ∀ g, P.ρ g a = a := fun g => by
      have := v.2.2 g p₀
      rw [const] at this
      exact this.symm
    have v1 : 1 ≤ s.net.nm P.ρ 0 v := by
      have l := (hv 0).add_const (s.net.nm P.ρ 0 v)
      rw [zero_add] at l
      refine ge_of_tendsto l (Eventually.of_forall fun j => ?_)
      rw [← nw j]
      calc s.net.nm P.ρ 0 (w j) = s.net.nm P.ρ 0 ((w j-v)+v) := by rw [sub_add_cancel]
        _ ≤ _ := map_add_le_add _ _ _
    have a0 : a ≠ 0 := fun z => by
      have : v = 0 := Subtype.ext (funext fun p => (const p).trans z)
      rw [this,map_zero] at v1
      exact absurd v1 (by norm_num)
    have pa : 0 < ‖a‖ := norm_pos_iff.mpr a0
    -- the directions are close to the invariant vector
    let H := M.toSect s
    obtain ⟨C,C0,hC⟩ := exists_low (G := H) M.pos
    set A := s.net.nm P.twist 0 H
    have A0 : 0 ≤ A := apply_nonneg _ _
    obtain ⟨j,hj⟩ : ∃ j, C*(A*‖a‖*s.net.nm P.ρ 0 (w j-v)) < ‖a‖^2 := by
      have l := ((hv 0).const_mul (A*‖a‖)).const_mul C
      rw [mul_zero,mul_zero] at l
      exact (l.eventually (gt_mem_nhds (by positivity : 0 < ‖a‖^2))).exists
    have pos : ∀ p, 0 < ⟪op (M.H p) a,(w j).1 p⟫ := by
      intro p
      obtain ⟨g,i,x,hx,rfl⟩ := s.net.cover p
      have hx2 : x ∈ closedBall (0 : K.E) 2 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
      have mv : ⟪op (M.H (g • s.net.c i x)) a,(w j).1 (g • s.net.c i x)⟫ =
          ⟪op (M.H (s.net.c i x)) a,(w j).1 (s.net.c i x)⟫ := by
        have := M.form_move g (s.net.c i x) a ((w j).1 (s.net.c i x))
        rw [inv] at this
        rw [(w j).2.2]; exact this
      rw [mv]
      set q := s.net.c i x
      have h₁ : ‖a‖^2 ≤ C*⟪op (M.H q) a,a⟫ := hC i x hx2 a
      have h₂ : ‖(w j).1 q-a‖ ≤ s.net.nm P.ρ 0 (w j-v) := by
        have := (nm_spec (w j-v) 0 i).point hx2
        change ‖(w j).1 q-v.1 q‖ ≤ _ at this
        rwa [const] at this
      have h₃ : ‖op (M.H q)‖ ≤ A := (nm_spec H 0 i).point hx2
      have h₄ : -(A*‖a‖*s.net.nm P.ρ 0 (w j-v)) ≤ ⟪op (M.H q) a,(w j).1 q-a⟫ := by
        refine le_trans (neg_le_neg ?_) (abs_le.mp (abs_real_inner_le_norm _ _)).1
        calc ‖op (M.H q) a‖*‖(w j).1 q-a‖ ≤ (‖op (M.H q)‖*‖a‖)*‖(w j).1 q-a‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ _ := by gcongr
      have e : ⟪op (M.H q) a,(w j).1 q⟫ = ⟪op (M.H q) a,a⟫+⟪op (M.H q) a,(w j).1 q-a⟫ := by
        rw [← inner_add_right,add_sub_cancel]
      rw [e]
      refine (mul_pos_iff_of_pos_left C0).mp ?_
      rw [mul_add]
      have := mul_le_mul_of_nonneg_left h₄ C0.le
      linarith
    have aU := s.affine (u (m j))
    have box : ∀ p, M.box (u (m j)).1 p = (ε (m j)*r j) • (w j).1 p+f p := fun p => by
      have h := congrArg (fun w : s.net.sect P.ρ => w.1 p) (eq (m j))
      rw [M.lap_drift] at h
      change M.box (u (m j)).1 p = ε (m j) • (u (m j)).1 p+f p at h
      rw [h]
      change _ = (ε (m j)*r j) • (r j)⁻¹ • (u (m j)).1 p+f p
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ (r0 j).ne',mul_one]
    have slope0 : ∀ p, K.slope v.1 p 0 = 0 := fun p => by
      have : (fun x => v.1 (K.c p x)) = fun _ => a := funext fun x => const _
      rw [ClosedHermitianForm.slope,this]; exact fderiv_const_apply a
    obtain ⟨Y,hY⟩ := hf a inv
    have d : ∀ p, 0 < ((M.pairing sv.smooth v.2.2 aU).sub Y).div p := fun p => by
      rw [OneForm.sub_div,M.pairing_div,box,slope0,hY,inner_add_right,real_inner_smul_right,const,
        Finset.sum_eq_zero fun k _ => by rw [zero_apply,map_zero,inner_zero_left],zero_add,
        add_sub_cancel_right]
      exact mul_pos (mul_pos (ε0 _) (r0 j)) (pos p)
    exact (d p₀).ne' (((M.pairing sv.smooth v.2.2 aU).sub Y).vanish (fun p => (d p).le) p₀)

/-- Invariant vectors are parallel. -/
theorem Metric.fixed (hM : M.Flat) {a : E} (ha : ∀ g, P.ρ g a = a) (p : X) (w : K.E) :
    M.conn.val p 0 w a = 0 := by
  let P₁ : Pair Γ (0 : ℝ →L[ℝ] ℝ) := ⟨1,1,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  let I₁ : Form (0 : ℝ →L[ℝ] ℝ) := Form.mk 1 (fun _ _ => rfl) fun _ => rfl
  let M₁ : K.Metric P₁ := ⟨fun _ => I₁,fun _ => contDiffOn_const,fun _ v hv => by
    change 0 < ⟪v,v⟫
    exact real_inner_self_pos.mpr hv,fun g p => Form.op_injective (ContinuousLinearMap.ext fun v => by
      rw [P₁.twist_apply]; rfl)⟩
  have z : ∀ p x v, M₁.conn.val p x v = 0 := fun p x v => by
    change logd (fun _ => I₁) x v = 0
    rw [logd_apply,fderiv_const_apply]
    change op (inv I₁)*op (0 : Form (0 : ℝ →L[ℝ] ℝ)) = 0
    rw [map_zero,mul_zero]
  have f : M₁.Flat := fun p => by
    refine Finset.sum_eq_zero fun k _ => ?_
    have : M₁.conn.val p = fun _ => 0 := funext fun x => ContinuousLinearMap.ext fun v => z p x v
    rw [this,fderiv_const_apply]; rfl
  have h := parallel_apply M₁ M (T := ContinuousLinearMap.toSpanSingleton ℝ a) (fun g v => by
    change v • a = P.ρ g (v • a)
    rw [map_smul,ha]) f hM p w 1
  rw [z] at h
  change M.conn.val p 0 w ((1 : ℝ) • a) = (0 : ℝ) • a at h
  rwa [one_smul,zero_smul] at h

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
