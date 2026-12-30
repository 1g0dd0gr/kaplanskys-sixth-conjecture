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

public import LeanK6.Rigidity.HarmonicForms.Potential

@[expose] public section

set_option autoImplicit false

/-! §4.1. The integrals of the weight form of a representation of finite
dimension between two points. They are additive, equivariant, compatible
with maps of representations and with pullback, they vanish for
semisimple representations, and for an extension of two semisimple
representations they are differences of an equivariant function. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X Γ' X' : Type} [Group Γ] [MulAction Γ X] [Group Γ'] [MulAction Γ' X']
  {K : ClosedHermitianForm Γ X} {K' : ClosedHermitianForm Γ' X'} (ex : Exact K) (ex' : Exact K') [Nonempty X] [Nonempty X']

section Columns
variable {n a b : ℕ} (ρ : Γ →* Module.End ℂ (Std n))

/-- A primitive of the weight. -/
def Exact.pot : X → Ho n n := (ex _ (homAct ρ ρ) (weight ρ).form (weight ρ).closed).choose

theorem Exact.pot_spec : Primitive (weight (K := K) ρ).form (ex.pot ρ) :=
  (ex _ (homAct ρ ρ) (weight ρ).form (weight ρ).closed).choose_spec

/-- The integral of the weight between two points. -/
def Exact.tour (x y : X) : Ho n n := ex.pot ρ y-ex.pot ρ x

theorem Exact.tour_eq {β : X → Ho n n} (h : Primitive (weight (K := K) ρ).form β) (x y : X) :
    ex.tour ρ x y = β y-β x := (ex.pot_spec ρ).unique h y x

theorem Exact.tour_add (x y z : X) : ex.tour ρ x y+ex.tour ρ y z = ex.tour ρ x z := by
  unfold Exact.tour; abel

theorem Exact.tour_act (g : Γ) (x y : X) :
    ex.tour ρ (g • x) (g • y) = homAct ρ ρ g (ex.tour ρ x y) := by
  obtain ⟨c,hc⟩ := (ex.pot_spec ρ).affine.move g
  rw [Exact.tour,Exact.tour,hc,hc,map_sub,add_sub_add_right_eq_sub]

variable {ρ} in
theorem Exact.tour_natural {ρ₁ : Γ →* Module.End ℂ (Std a)} {ρ₂ : Γ →* Module.End ℂ (Std b)}
    (T : Ho a b) (hT : ∀ g v, T.fn (ρ₁ g v) = ρ₂ g (T.fn v)) (x y : X) :
    mulL a b b (ex.tour ρ₂ x y) T = mulL a a b T (ex.tour ρ₁ x y) := by
  have h₁ := ex.pot_spec ρ₁
  have h₂ := ex.pot_spec ρ₂
  have s₁ := h₁.smooth.map (mulL a a b T)
  have s₂ := h₂.smooth.map ((mulL a b b).flip T)
  have c := constant (u := fun p => (mulL a b b).flip T (ex.pot ρ₂ p)-mulL a a b T (ex.pot ρ₁ p))
    (fun p => (s₂ p).sub (s₁ p)) (fun p => by
      have h0 := centre_mem (K := K) p
      refine (Coef.slope_sub s₂ s₁ p h0).trans (sub_eq_zero.mpr ?_)
      rw [slope_map _ h₂.smooth p h0,slope_map _ h₁.smooth p h0,h₂.slope p 0 h0,h₁.slope p 0 h0]
      exact ContinuousLinearMap.ext fun v => weight_natural T hT p h0 v) y x
  have c' : mulL a b b (ex.pot ρ₂ y) T-mulL a a b T (ex.pot ρ₁ y) =
    mulL a b b (ex.pot ρ₂ x) T-mulL a a b T (ex.pot ρ₁ x) := c
  rw [Exact.tour,Exact.tour,map_sub,map_sub,sub_apply]
  exact sub_eq_sub_iff_sub_eq_sub.mp c'

variable {ρ} in
theorem Exact.tour_zero (h : Semisimple ρ) (x y : X) : ex.tour ρ x y = 0 := by
  have p := ex.pot_spec ρ
  refine sub_eq_zero.mpr (constant p.smooth (fun p' => ?_) y x)
  have h0 := centre_mem (K := K) p'
  exact (p.slope p' 0 h0).trans (ContinuousLinearMap.ext fun v => weight_zero h p' h0 v)

theorem Exact.tour_pull {f : X → X'} {θ : Γ →* Γ'} (hf : Hol K K' f)
    (eq : ∀ g p, f (g • p) = θ g • f p) (ρ : Γ' →* Module.End ℂ (Std n)) (x y : X) :
    ex.tour (ρ.comp θ) x y = ex'.tour ρ (f x) (f y) :=
  ex.tour_eq _ (primitive_pull hf eq ex' (ex'.pot_spec ρ)) x y
end Columns

section General
variable {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]

variable (V) in
/-- Coordinates on a space of finite dimension. -/
def coords : V ≃ₗ[ℂ] Std (finrank ℂ V) := LinearEquiv.ofFinrankEq _ _ (by simp)

/-- The integral of the weight of a representation. -/
def Exact.integral (ρ : Γ →* Module.End ℂ V) (x y : X) : Module.End ℂ V :=
  (coords V).symm.toLinearMap ∘ₗ (ex.tour (moved ρ (coords V)) x y).fn.toLinearMap ∘ₗ
    (coords V).toLinearMap

theorem Exact.integral_apply (ρ : Γ →* Module.End ℂ V) (x y : X) (v : V) :
    ex.integral ρ x y v = (coords V).symm ((ex.tour (moved ρ (coords V)) x y).fn (coords V v)) := rfl

theorem Exact.integral_add (ρ : Γ →* Module.End ℂ V) (x y z : X) :
    ex.integral ρ x y+ex.integral ρ y z = ex.integral ρ x z := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.add_apply,integral_apply,integral_apply,integral_apply,← map_add,
    ← ex.tour_add _ x y z]; rfl

theorem Exact.integral_act (ρ : Γ →* Module.End ℂ V) (g : Γ) (x y : X) :
    ex.integral ρ (g • x) (g • y) = ρ g*ex.integral ρ x y*ρ g⁻¹ := by
  refine LinearMap.ext fun v => (coords V).injective ?_
  change coords V (ex.integral ρ (g • x) (g • y) v) = coords V (ρ g (ex.integral ρ x y (ρ g⁻¹ v)))
  rw [moved_apply,integral_apply,integral_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,moved_apply,ex.tour_act]; rfl

theorem Exact.integral_natural {ρ₁ : Γ →* Module.End ℂ V₁} {ρ₂ : Γ →* Module.End ℂ V₂}
    (T : V₁ →ₗ[ℂ] V₂) (hT : ∀ g v, T (ρ₁ g v) = ρ₂ g (T v)) (x y : X) (v : V₁) :
    ex.integral ρ₂ x y (T v) = T (ex.integral ρ₁ x y v) := by
  let T' : Std (finrank ℂ V₁) →ₗ[ℂ] Std (finrank ℂ V₂) :=
    (coords V₂).toLinearMap ∘ₗ T ∘ₗ (coords V₁).symm.toLinearMap
  have e : ∀ v, T' (coords V₁ v) = coords V₂ (T v) := fun v => by
    change coords V₂ (T ((coords V₁).symm (coords V₁ v))) = _
    rw [LinearEquiv.symm_apply_apply]
  have h := ex.tour_natural (ρ₁ := moved ρ₁ (coords V₁)) (ρ₂ := moved ρ₂ (coords V₂))
    (Ho.of (LinearMap.toContinuousLinearMap T')) (fun g w => by
      obtain ⟨v,rfl⟩ := (coords V₁).surjective w
      change T' (moved ρ₁ (coords V₁) g (coords V₁ v)) = moved ρ₂ (coords V₂) g (T' (coords V₁ v))
      rw [← moved_apply,e,e,hT,moved_apply]) x y
  have h' : (ex.tour (moved ρ₂ (coords V₂)) x y).fn (T' (coords V₁ v)) =
    T' ((ex.tour (moved ρ₁ (coords V₁)) x y).fn (coords V₁ v)) :=
      congrArg (fun A : Ho _ _ => A.fn (coords V₁ v)) h
  refine (coords V₂).injective ?_
  rw [integral_apply,integral_apply,LinearEquiv.apply_symm_apply,← e v,h',← e,
    LinearEquiv.apply_symm_apply]

theorem Exact.integral_zero {ρ : Γ →* Module.End ℂ V} (h : Semisimple ρ) (x y : X) :
    ex.integral ρ x y = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [integral_apply,ex.tour_zero (h.transport (coords V) fun g x => moved_apply ρ _ g x)]
  exact map_zero (coords V).symm

theorem Exact.integral_pull {f : X → X'} {θ : Γ →* Γ'} (hf : Hol K K' f)
    (eq : ∀ g p, f (g • p) = θ g • f p) (ρ : Γ' →* Module.End ℂ V) (x y : X) :
    ex.integral (ρ.comp θ) x y = ex'.integral ρ (f x) (f y) := by
  refine LinearMap.ext fun v => ?_
  rw [integral_apply,integral_apply,← ex.tour_pull ex' hf eq]; rfl

/-- The integrals of the weight of an extension of two semisimple representations. -/
theorem Exact.integral_two {ρ₁ : Γ →* Module.End ℂ V₁} {ρ : Γ →* Module.End ℂ V}
    {ρ₂ : Γ →* Module.End ℂ V₂} (i : V₁ →ₗ[ℂ] V) (q : V →ₗ[ℂ] V₂) (hi : Function.Injective i)
    (hq : Function.Surjective q) (mid : ∀ v, q v = 0 ↔ ∃ u, i u = v)
    (mi : ∀ g u, i (ρ₁ g u) = ρ g (i u)) (mq : ∀ g v, q (ρ g v) = ρ₂ g (q v))
    (h₁ : Semisimple ρ₁) (h₂ : Semisimple ρ₂) :
    ∃ P : X → Module.End ℂ V, (∀ g x, P (g • x) = ρ g*P x*ρ g⁻¹) ∧ (∀ x u, P x (i u) = 0) ∧
      (∀ x v, q (P x v) = q v) ∧ ∀ x y, P y-P x = -ex.integral ρ x y := by
  set c := coords V
  set ρ' := moved ρ c
  have mc : ∀ g v, c (ρ g v) = ρ' g (c v) := fun g v => moved_apply ρ c g v
  let q' : Std (finrank ℂ V) →ₗ[ℂ] V₂ := q ∘ₗ c.symm.toLinearMap
  have q'c : ∀ v, q' (c v) = q v := fun v => congrArg q (c.symm_apply_apply v)
  have mq' : ∀ g w, q' (ρ' g w) = ρ₂ g (q' w) := fun g w => by
    obtain ⟨v,rfl⟩ := c.surjective w
    rw [← mc,q'c,q'c,mq]
  obtain ⟨S,hS,-,-⟩ := exists_split (ρ := ρ') (LinearMap.ker q') fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [mq',hx,map_zero]
  have ker : ∀ w, q' w = 0 ↔ S.q.fn w = 0 := fun w => LinearMap.mem_ker.symm.trans (hS w)
  have q's : ∀ w, q' (S.sec.fn (S.q.fn w)) = q' w := fun w => by
    have h : q' (S.i.fn (S.ret.fn w)) = 0 := (ker _).mpr (S.q_i _)
    conv_rhs => rw [← S.sum w,map_add,h,zero_add]
  -- the two factors
  have s₂ : Semisimple S.ρ₂ := by
    let f : Std S.b →ₗ[ℂ] V₂ := q' ∘ₗ S.sec.fn.toLinearMap
    have fb : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).mpr fun u hu => ?_,fun v => ?_⟩
      · exact (S.q_sec u).symm.trans ((ker (S.sec.fn u)).mp hu)
      · obtain ⟨x,rfl⟩ := hq v
        exact ⟨S.q.fn (c x),(q's _).trans (q'c x)⟩
    refine h₂.transport (LinearEquiv.ofBijective f fb).symm fun g x => ?_
    obtain ⟨u,rfl⟩ := (LinearEquiv.ofBijective f fb).surjective x
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_eq]
    change ρ₂ g (q' (S.sec.fn u)) = q' (S.sec.fn (S.ρ₂ g u))
    rw [← mq',← q's]
    congr 2
    rw [S.move_q,S.q_sec]
  have iW : ∀ u, S.i.fn (S.ret.fn (c (i u))) = c (i u) := fun u => by
    have h : S.q.fn (c (i u)) = 0 := (ker _).mp ((q'c _).trans ((mid _).mpr ⟨u,rfl⟩))
    have := S.sum (c (i u))
    rwa [h,map_zero,add_zero] at this
  have s₁ : Semisimple S.ρ₁ := by
    let f : V₁ →ₗ[ℂ] Std S.a := S.ret.fn.toLinearMap ∘ₗ c.toLinearMap ∘ₗ i
    have fb : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).mpr fun u hu => ?_,fun w => ?_⟩
      · have h : S.ret.fn (c (i u)) = 0 := hu
        have := iW u
        rw [h,map_zero] at this
        exact hi (c.injective (by rw [← this,map_zero,map_zero]))
      · have h : q (c.symm (S.i.fn w)) = 0 := (ker _).mpr (S.q_i w)
        obtain ⟨u,hu⟩ := (mid _).mp h
        refine ⟨u,?_⟩
        change S.ret.fn (c (i u)) = w
        rw [hu,c.apply_symm_apply,S.ret_i]
    refine h₁.transport (LinearEquiv.ofBijective f fb) fun g u => ?_
    change S.ret.fn (c (i (ρ₁ g u))) = S.ρ₁ g (S.ret.fn (c (i u)))
    rw [mi,mc,← iW u,S.move_i,S.ret_i,S.ret_i]
  obtain ⟨P,sP,mP,Pi,Pq,dP⟩ := weight_two (K := K) S s₁ s₂
  have t : ∀ x y, P y-P x = -ex.tour ρ' x y := fun x y => by
    have h : Primitive (weight (K := K) ρ').form fun p => -P p := by
      refine ⟨fun p => (sP p).neg,fun p x hx => ?_⟩
      refine (fderiv_fun_neg (f := fun x => P (K.c p x)) (x := x)).trans ?_
      refine ContinuousLinearMap.ext fun v => ?_
      change -(K.slope P p x v) = _
      rw [dP p x hx,neg_neg]
    rw [ex.tour_eq _ h]; abel
  refine ⟨fun x => c.symm.toLinearMap ∘ₗ (P x).fn.toLinearMap ∘ₗ c.toLinearMap,fun g x => ?_,
    fun x u => ?_,fun x v => ?_,fun x y => ?_⟩
  · refine LinearMap.ext fun v => c.injective ?_
    change c (c.symm ((P (g • x)).fn (c v))) = c (ρ g (c.symm ((P x).fn (c (ρ g⁻¹ v)))))
    rw [mc,c.apply_symm_apply,c.apply_symm_apply,mc,mP]; rfl
  · change c.symm ((P x).fn (c (i u))) = 0
    rw [← iW,Pi,map_zero]
  · change q' ((P x).fn (c v)) = q v
    rw [← q'c,← sub_eq_zero,← map_sub,ker,map_sub,Pq,sub_self]
  · refine LinearMap.ext fun v => c.injective ?_
    have h := congrArg (fun A : Ho _ _ => A.fn (c v)) (t x y)
    change c (c.symm ((P y).fn (c v))-c.symm ((P x).fn (c v))) =
      c (-c.symm ((ex.tour ρ' x y).fn (c v)))
    rw [← map_sub,← map_neg,c.apply_symm_apply,c.apply_symm_apply]
    exact h
end General
end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
