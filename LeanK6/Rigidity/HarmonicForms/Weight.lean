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

public import LeanK6.Rigidity.HarmonicForms.Sum

@[expose] public section

set_option autoImplicit false

/-! §4.1. The sum of the two forms of a representation. It is a closed
equivariant one-form with values in the operators, compatible with the maps
of representations. It vanishes for semisimple representations, and for an
extension of two semisimple representations it is the derivative of an
equivariant function. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

/-- The sum of two one-forms with values in a representation. -/
def Field.add {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ → V →L[ℝ] V}
    (F G : K.Field σ) : K.Field σ where
  val p x := F.val p x+G.val p x
  smooth p := (F.smooth p).add (G.smooth p)
  law p q g y hy φ hφ hp e w := by
    change F.val q y w+G.val q y w =
      σ g (F.val p (φ y) (fderiv ℝ φ y w)+G.val p (φ y) (fderiv ℝ φ y w))
    rw [F.law p q g y hy φ hφ hp e,G.law p q g y hy φ hφ hp e,map_add]

section Both
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J}

/-- Solutions of the harmonic equation have no curl for either choice of the
imaginary unit. -/
theorem Metric.solution_curl (M : K.Metric P) (hM : M.Flat) {F : X → E} (hF : K.Affine P.ρ F)
    (h : ∀ p, M.box F p = 0) {j : E →L[ℝ] E} (jj : ∀ a, j (j a) = -a)
    (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p))
    (v w : K.E) : dol₁ j (bar j (M.conn.val p)) (K.slope F p) x v w = 0 := by
  refine dol_of_tor jj (M.tor_zero jρ hF.d (fun p v w => ?_) p hx v w)
  have s := fun a b => hess_symm (at_two isOpen_ball (hF.smooth p) (centre_mem p)) a b
  have u := M.affine_pluri hM hF h p v (turn K.E w)
  rw [hop,turn_turn] at u
  change fderiv ℝ (K.slope F p) 0 (turn K.E v) w+M.conn.val p 0 (turn K.E v) (K.slope F p 0 w)-
    (fderiv ℝ (K.slope F p) 0 (turn K.E w) v+M.conn.val p 0 (turn K.E w) (K.slope F p 0 v))+
      j (fderiv ℝ (K.slope F p) 0 v w-fderiv ℝ (K.slope F p) 0 w v) = 0
  have s₁ : fderiv ℝ (K.slope F p) 0 v w = fderiv ℝ (K.slope F p) 0 w v := s v w
  have s₂ : fderiv ℝ (K.slope F p) 0 v (turn K.E w) = fderiv ℝ (K.slope F p) 0 (turn K.E w) v :=
    s v (turn K.E w)
  rw [s₂,map_neg,map_neg,map_neg] at u
  rw [s₁,sub_self,map_zero,add_zero]
  have u' := (smul_eq_zero.mp u).resolve_left (by norm_num)
  rw [← neg_eq_zero,← u']; abel
end Both

section Length
variable {n : ℕ} {ρ : Γ →* Module.End ℂ (Std n)} (S : Split ρ)

/-- For an extension of two representations with harmonic metrics one function works for
both choices of the imaginary unit. -/
theorem exists_both [Nonempty X] {M₁ : K.Metric (cpx S.ρ₁)} (h₁ : M₁.Flat) {M₂ : K.Metric (cpx S.ρ₂)}
    (h₂ : M₂.Flat) : ∃ F : X → Ho S.b S.a, K.Smooth F ∧
      (∀ g p, F (g • p) = homAct S.ρ₂ S.ρ₁ g (F p)+S.z g) ∧ ∀ ε : ℂ, ε*ε = -1 →
        ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w,
          ((ofMetric ε M₂ h₂).hom ε (ofMetric ε M₁ h₁)).d₁ (K.slope F p) p x v w = 0 := by
  have hM := homMetric_flat M₂ M₁ h₂ h₁
  obtain ⟨G,sG,mG,bG⟩ := (homMetric M₂ M₁).exists_solution hM (z := fun g => tabh S.b S.a (S.z g))
    fun g h => by rw [S.z_mul,map_add,tabh_act]
  let T : Hs S.b S.a →L[ℝ] Ho S.b S.a := (tabh S.b S.a).symm.toContinuousLinearMap
  have TT : ∀ u, tabh S.b S.a (T u) = u := (tabh S.b S.a).apply_symm_apply
  have sF : K.Smooth fun p => T (G p) := sG.map T
  have aG : K.Affine (homPair S.ρ₂ S.ρ₁).ρ G := ⟨sG,fun g => ⟨_,mG g⟩⟩
  refine ⟨fun p => T (G p),sF,fun g p => (tabh S.b S.a).injective ?_,fun ε hε p x hx v w => ?_⟩
  · beta_reduce
    rw [TT,mG,map_add,tabh_act,TT]
  · let T' : Ho S.b S.a →L[ℝ] Hs S.b S.a := (tabh S.b S.a).toContinuousLinearMap
    have e : ∀ y ∈ ball (0 : K.E) (K.r p), K.slope G p y =
        T'.comp (K.slope (fun p => T (G p)) p y) := fun y hy => by
      rw [← slope_map T' sF p hy]
      congr 1
      exact funext fun p => (TT _).symm
    have c := (homMetric M₂ M₁).solution_curl hM aG bG (scaleT_twice hε) scaleT_act p hx v w
    have d := dol₁_map (θ := ((ofMetric ε M₂ h₂).hom ε (ofMetric ε M₁ h₁)).θ p)
      (j := scaleL ε S.b S.a) (j' := scaleT ε S.b S.a)
      (θ' := bar (scaleT ε S.b S.a) ((homMetric M₂ M₁).conn.val p)) T' (fun (u : Ho S.b S.a) => map_smul tab ε (Ho.fn u))
      (fun v (u : Ho S.b S.a) => flat_θ M₂ M₁ (fun p x _ v => ofMetric_apply ε M₂ h₂ p x v)
        (fun p x _ v => ofMetric_apply ε M₁ h₁ p x v) p hx v u) isOpen_ball hx
          (Coef.slope_smooth sF p) v w
    have z := (d.symm.trans (dol₁_congr isOpen_ball e hx v w).symm).trans c
    exact (tabh S.b S.a).injective (z.trans (map_zero (tabh S.b S.a)).symm)
end Length

section Weight
variable [Nonempty X] {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n))

theorem unit_plus : Complex.I*Complex.I = -1 := Complex.I_mul_I
theorem unit_minus : (-Complex.I)*(-Complex.I) = -1 := by rw [neg_mul_neg,Complex.I_mul_I]

/-- The form for the first choice of the imaginary unit. -/
def plus : K.Loc ρ := (exists_good (K := K) unit_plus n ρ).choose
theorem plus_good : Good K Complex.I (plus (K := K) ρ) := (exists_good unit_plus n ρ).choose_spec

/-- The form for the second choice of the imaginary unit. -/
def minus : K.Loc ρ := (exists_good (K := K) unit_minus n ρ).choose
theorem minus_good : Good K (-Complex.I) (minus (K := K) ρ) := (exists_good unit_minus n ρ).choose_spec

/-- The sum of the two forms. -/
def weight : K.Loc ρ where
  form := (plus ρ).form.add (minus ρ).form
  closed p x hx v w := by
    have d₁ := (plus (K := K) ρ).form.diff p hx
    have d₂ := (minus (K := K) ρ).form.diff p hx
    change fderiv ℝ (fun x => (plus ρ).form.val p x+(minus ρ).form.val p x) x v w =
      fderiv ℝ (fun x => (plus ρ).form.val p x+(minus ρ).form.val p x) x w v
    rw [fderiv_fun_add d₁ d₂]
    simp only [add_apply]
    rw [(plus ρ).closed p x hx v w,(minus ρ).closed p x hx v w]

theorem weight_apply (p : X) (x v : K.E) : (weight ρ).form.val p x v =
    (plus ρ).form.val p x v+(minus ρ).form.val p x v := rfl

variable {ρ}

/-- Any two iterated extensions with the same representation have the same form. -/
theorem Good.unique {ε : ℂ} (hε : ε*ε = -1) {V V' : K.Loc ρ} (g : Good K ε V) (g' : Good K ε V') (p : X)
    {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) : V.form.val p x v = V'.form.val p x v := by
  have h := Good.natural hε g g' (Ho.one n) (fun _ _ => rfl) p hx v
  rw [one_mulL,mulL_one] at h
  exact h.symm

/-- The weight in terms of any two iterated extensions. -/
theorem weight_eq {V V' : K.Loc ρ} (g : Good K Complex.I V) (g' : Good K (-Complex.I) V') (p : X)
    {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    (weight ρ).form.val p x v = V.form.val p x v+V'.form.val p x v := by
  rw [weight_apply,(plus_good ρ).unique unit_plus g p hx,(minus_good ρ).unique unit_minus g' p hx]

/-- The weight is compatible with the maps of representations. -/
theorem weight_natural {a b : ℕ} {ρ₁ : Γ →* Module.End ℂ (Std a)} {ρ₂ : Γ →* Module.End ℂ (Std b)}
    (T : Ho a b) (hT : ∀ g v, T.fn (ρ₁ g v) = ρ₂ g (T.fn v)) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    mulL a b b ((weight ρ₂).form.val p x v) T = mulL a a b T ((weight ρ₁).form.val p x v) := by
  rw [weight_apply,weight_apply,map_add,map_add,add_apply,
    (plus_good ρ₁).natural unit_plus (plus_good ρ₂) T hT p hx,
    (minus_good ρ₁).natural unit_minus (minus_good ρ₂) T hT p hx]

theorem ofMetric_cancel {M : K.Metric (cpx ρ)} (hM : M.Flat) (p : X) (x v : K.E) :
    (ofMetric Complex.I M hM).form.val p x v+(ofMetric (-Complex.I) M hM).form.val p x v = 0 := by
  rw [ofMetric_apply,ofMetric_apply,← add_smul]
  have : -(Complex.I/2)+-(-Complex.I/2) = 0 := by ring
  rw [this,zero_smul]

theorem exists_metric_of_semisimple (h : Semisimple ρ) : ∃ M : K.Metric (cpx ρ), M.Flat := by
  have e : moved ρ (LinearEquiv.refl ℂ (Std n)) = ρ :=
    MonoidHom.ext fun g => LinearMap.ext fun v => rfl
  have := exists_flat_semisimple (K := K) (Std n) ρ h n (LinearEquiv.refl ℂ (Std n))
  rwa [e] at this

/-- The weight of a semisimple representation is zero. -/
theorem weight_zero (h : Semisimple ρ) (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p))
    (v : K.E) : (weight ρ).form.val p x v = 0 := by
  obtain ⟨M,hM⟩ := exists_metric_of_semisimple (K := K) h
  rw [weight_eq (ofMetric_good _ M hM) (ofMetric_good _ M hM) p hx,ofMetric_cancel]

/-- The weight of an extension of two semisimple representations is the derivative of an
equivariant function. -/
theorem weight_two (S : Split ρ) (h₁ : Semisimple S.ρ₁) (h₂ : Semisimple S.ρ₂) :
    ∃ P : X → Ho n n, K.Smooth P ∧ (∀ g p, P (g • p) = homAct ρ ρ g (P p)) ∧
      (∀ p u, (P p).fn (S.i.fn u) = 0) ∧ (∀ p u, S.q.fn ((P p).fn u) = S.q.fn u) ∧
        ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v,
          K.slope P p x v = -(weight ρ).form.val p x v := by
  obtain ⟨M₁,f₁⟩ := exists_metric_of_semisimple (K := K) h₁
  obtain ⟨M₂,f₂⟩ := exists_metric_of_semisimple (K := K) h₂
  obtain ⟨F,sF,mF,fl⟩ := exists_both S f₁ f₂
  have g₁ := good_extension S (ofMetric Complex.I M₁ f₁) (ofMetric Complex.I M₂ f₂) sF mF
    (fl _ unit_plus) (ofMetric_good _ M₁ f₁) (ofMetric_good _ M₂ f₂)
  have g₂ := good_extension S (ofMetric (-Complex.I) M₁ f₁) (ofMetric (-Complex.I) M₂ f₂) sF mF
    (fl _ unit_minus) (ofMetric_good _ M₁ f₁) (ofMetric_good _ M₂ f₂)
  let R : Ho S.b n →L[ℝ] Ho n n := (mulL n S.b n).flip S.q
  have ss := secF_smooth S sF
  refine ⟨fun p => R (secF S F p),ss.map R,fun g p => ?_,fun p u => ?_,fun p u => ?_,
    fun p x hx v => ?_⟩
  · change mulL n S.b n (secF S F (g • p)) S.q = homAct ρ ρ g (mulL n S.b n (secF S F p) S.q)
    rw [homAct_comp ρ S.ρ₂ ρ,act_q,secF_equiv S mF]
  · change (secF S F p).fn (S.q.fn (S.i.fn u)) = 0
    rw [S.q_i,map_zero]
  · change S.q.fn (S.sec.fn (S.q.fn u)+S.i.fn ((F p).fn (S.q.fn u))) = S.q.fn u
    rw [map_add,S.q_sec,S.q_i,add_zero]
  · rw [weight_eq g₁ g₂ p hx,slope_map R ss p hx]
    refine Ho.ext fun u => ?_
    change (K.slope (secF S F) p x v).fn (S.q.fn u) = -((valF S Complex.I (ofMetric Complex.I M₁ f₁)
      (ofMetric Complex.I M₂ f₂) F p x v).fn u+(valF S (-Complex.I) (ofMetric (-Complex.I) M₁ f₁)
        (ofMetric (-Complex.I) M₂ f₂) F p x v).fn u)
    have c₁ : ∀ w, ((ofMetric (-Complex.I) M₁ f₁).form.val p x v).fn w =
        -((ofMetric Complex.I M₁ f₁).form.val p x v).fn w := fun w =>
      eq_neg_of_add_eq_zero_right (congrArg (fun A : Ho S.a S.a => A.fn w) (ofMetric_cancel f₁ p x v))
    have c₂ : ∀ w, ((ofMetric (-Complex.I) M₂ f₂).form.val p x v).fn w =
        -((ofMetric Complex.I M₂ f₂).form.val p x v).fn w := fun w =>
      eq_neg_of_add_eq_zero_right (congrArg (fun A : Ho S.b S.b => A.fn w) (ofMetric_cancel f₂ p x v))
    rw [slope_secF S sF p hx,valF_fn,valF_fn,dlF_fn,dlF_fn,c₁,c₁,c₂]
    change S.i.fn ((K.slope F p x v).fn (S.q.fn u)) = _
    simp only [map_add,map_sub,map_neg,Ho.map_real,map_smul,neg_smul]
    module
end Weight
end ClosedHermitianForm
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
