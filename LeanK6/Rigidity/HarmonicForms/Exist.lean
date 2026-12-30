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

public import LeanK6.Rigidity.HarmonicForms.Split

@[expose] public section

set_option autoImplicit false

/-! §4.1. Existence of the form of type (1,0) for every representation, its
uniqueness and its compatibility with the maps of representations. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

/-- The complex linear part with values in the space of maps. -/
def clh (n : ℕ) : (Std n →L[ℝ] Std n) →L[ℝ] Ho n n := LinearMap.toContinuousLinearMap
  { toFun := fun A => Ho.of (cl A)
    map_add' := fun A B => map_add cl A B
    map_smul' := fun r A => map_smul cl r A }

theorem clh_apply (n : ℕ) (A : Std n →L[ℝ] Std n) : clh n A = Ho.of (cl A) := rfl

theorem clh_fn (n : ℕ) (A : Std n →L[ℝ] Std n) (v : Std n) :
    (clh n A).fn v = (1/2 : ℝ) • (A v-turn (Std n) (A (turn (Std n) v))) := rfl

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {n : ℕ} {ρ : Γ →* Module.End ℂ (Std n)}

/-- The form of a harmonic metric. -/
def ofMetric (ε : ℂ) (M : K.Metric (cpx ρ)) (hM : M.Flat) : K.Loc ρ where
  form := {
    val := fun p x => ((scaleL ε n n).comp (clh n)).comp (bar 1 (M.conn.val p) x)
    smooth := fun p => contDiffOn_const.clm_comp (bar_smooth (M.conn.smooth p))
    law := fun p q g y hy φ hφ hp e w => Ho.ext fun u => by
      have h := M.conn.law p q g y hy φ hφ hp e (turn K.E w)
      rw [Split.act_fn]
      change ε • (clh n (bar 1 (M.conn.val q) y w)).fn u =
        ρ g (ε • (clh n (bar 1 (M.conn.val p) (φ y) (fderiv ℝ φ y w))).fn (ρ g⁻¹ u))
      rw [map_smul,clh_fn,clh_fn,bar_apply,bar_apply,bar_apply,bar_apply,h,
        fderiv_turn hφ.self_of_nhds]
      set A := M.conn.val p (φ y) (turn K.E (fderiv ℝ φ y w))
      have c : ∀ u, conj (cpx ρ) g A u = ρ g (A (ρ g⁻¹ u)) := fun u => rfl
      have t : ∀ g u, ρ g (turn (Std n) u) = turn (Std n) (ρ g u) := fun g u => map_smul (ρ g) _ u
      have r : ∀ (r : ℝ) u, ρ g (r • u) = r • ρ g u := fun r u => by
        rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
      change ε • (1/2 : ℝ) • ((-(1/2 : ℝ)) • conj (cpx ρ) g A u-turn (Std n) ((-(1/2 : ℝ)) •
        conj (cpx ρ) g A (turn (Std n) u))) = ε • ρ g ((1/2 : ℝ) • ((-(1/2 : ℝ)) • A (ρ g⁻¹ u)-
          turn (Std n) ((-(1/2 : ℝ)) • A (turn (Std n) (ρ g⁻¹ u)))))
      rw [c,c,r,map_sub,r,t,t,r] }
  closed p x hx v w := by
    have d := (has_at isOpen_ball (bar_smooth (j := (1 : Std n →L[ℝ] Std n))
      (M.conn.smooth p)) hx).differentiableAt
    have e : ∀ v w, fderiv ℝ (fun x => ((scaleL ε n n).comp (clh n)).comp (bar 1 (M.conn.val p) x)) x
        v w = (scaleL ε n n).comp (clh n) (fderiv ℝ (bar 1 (M.conn.val p)) x v w) := fun v w =>
      comp_deriv _ d v w
    change fderiv ℝ (fun x => ((scaleL ε n n).comp (clh n)).comp (bar 1 (M.conn.val p) x)) x v w =
      fderiv ℝ (fun x => ((scaleL ε n n).comp (clh n)).comp (bar 1 (M.conn.val p) x)) x w v
    rw [e,e,M.bar_closed hM p hx v w]

theorem ofMetric_apply (ε : ℂ) (M : K.Metric (cpx ρ)) (hM : M.Flat) (p : X) (x v : K.E) :
    (ofMetric ε M hM).form.val p x v = (-(ε/2)) • Ho.of (cl (M.conn.val p x (turn K.E v))) :=
  Ho.ext fun u => by
    change ε • (1/2 : ℝ) • ((-(1/2 : ℝ)) • M.conn.val p x (turn K.E v) u-turn (Std n)
      ((-(1/2 : ℝ)) • M.conn.val p x (turn K.E v) (turn (Std n) u))) =
        (-(ε/2)) • (1/2 : ℝ) • (M.conn.val p x (turn K.E v) u-
          turn (Std n) (M.conn.val p x (turn K.E v) (turn (Std n) u)))
    have h : (-(ε/2)) = ε*((-(1/2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h,mul_smul,Complex.coe_smul,map_smul]
    congr 1
    module

theorem ofMetric_good (ε : ℂ) (M : K.Metric (cpx ρ)) (hM : M.Flat) : Good K ε (ofMetric ε M hM) :=
  Good.flat _ M hM fun p x _ v => ofMetric_apply ε M hM p x v

/-- The metric on the zero space. -/
def nullMetric (ρ : Γ →* Module.End ℂ (Std 0)) : K.Metric (cpx ρ) where
  H _ := Form.mk 1 (fun _ _ => rfl) fun _ => rfl
  smooth _ := contDiffOn_const
  pos _ v hv := (hv (Subsingleton.elim v 0)).elim
  equiv _ _ := Form.op_injective (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)

theorem nullMetric_flat (ρ : Γ →* Module.End ℂ (Std 0)) : (nullMetric (K := K) ρ).Flat := fun _ =>
  ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _

/-- Every representation is an iterated extension of representations with harmonic
metrics, split by flat families. -/
theorem exists_good [Nonempty X] {ε : ℂ} (hε : ε*ε = -1) : ∀ (n : ℕ) (ρ : Γ →* Module.End ℂ (Std n)),
    ∃ V : K.Loc ρ, Good K ε V := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ
  by_cases s : Simple ρ
  · cases n with
    | zero => exact ⟨_,ofMetric_good ε (nullMetric ρ) (nullMetric_flat ρ)⟩
    | succ m =>
      obtain ⟨M,hM⟩ := K.exists_flat s
      exact ⟨_,ofMetric_good ε M hM⟩
  · simp only [Simple] at s
    push Not at s
    obtain ⟨W,hW,nb,nt⟩ := s
    obtain ⟨S,-,ea,eb⟩ := exists_split W hW
    have la : S.a < n := by
      have := Submodule.finrank_lt nt
      rwa [finrank_euclideanSpace_fin,← ea] at this
    have lb : S.b < n := by
      have : S.a ≠ 0 := fun h => nb (Submodule.finrank_eq_zero.mp (ea.symm.trans h))
      omega
    obtain ⟨V₁,g₁⟩ := ih S.a la S.ρ₁
    obtain ⟨V₂,g₂⟩ := ih S.b lb S.ρ₂
    obtain ⟨F,sF,mF,fl⟩ := exists_function S hε g₁ g₂
    exact ⟨_,good_extension S V₁ V₂ sF mF fl g₁ g₂⟩

theorem Coef.d₁_zero (C : K.Coef) (p : X) (x v w : K.E) : C.d₁ (fun _ => 0) p x v w = 0 := by
  rw [Coef.d₁,dol₁,fderiv_const_apply]
  simp

/-- The maps of representations are compatible with the forms. -/
theorem Good.natural [Nonempty X] {ε : ℂ} (hε : ε*ε = -1) {a b : ℕ}
    {ρ₁ : Γ →* Module.End ℂ (Std a)} {ρ₂ : Γ →* Module.End ℂ (Std b)} {V₁ : K.Loc ρ₁} {V₂ : K.Loc ρ₂}
    (g₁ : Good K ε V₁) (g₂ : Good K ε V₂) (T : Ho a b) (hT : ∀ g v, T.fn (ρ₁ g v) = ρ₂ g (T.fn v))
    (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    mulL a b b (V₂.form.val p x v) T = mulL a a b T (V₁.form.val p x v) := by
  have s : ∀ p, K.slope (fun _ : X => T) p = fun _ => 0 := fun p => funext fun x =>
    fderiv_const_apply _
  have z := (g₁.nice hε g₂).l0 (fun _ => T) (fun _ => contDiffOn_const) (fun g p => by
    refine Ho.ext fun v => ?_
    change _ = ρ₂ g (T.fn (ρ₁ g⁻¹ v))
    rw [← hT,Split.inv_apply']) (fun p x _ v w =>
      (congrArg (fun ζ => (V₁.hom ε V₂).d₁ ζ p x v w) (s p)).trans
        ((V₁.hom ε V₂).d₁_zero p x v w)) p x hx v
  change (1/2 : ℝ) • (K.slope (fun _ : X => T) p x v-ε • K.slope (fun _ : X => T) p x (turn K.E v))+
    (mulL a b b (V₂.form.val p x v) T-mulL a a b T (V₁.form.val p x v)) = 0 at z
  rw [s p] at z
  change (1/2 : ℝ) • ((0 : Ho a b)-ε • (0 : Ho a b))+_ = 0 at z
  rw [smul_zero,sub_zero,smul_zero,zero_add] at z
  exact sub_eq_zero.mp z
end ClosedHermitianForm
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
