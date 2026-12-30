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

public import LeanK6.Rigidity.HarmonicForms.Correct

@[expose] public section

set_option autoImplicit false

/-! §4.1. Systems of coefficients. Two properties of a system: a function with
closed part of type (1,0) of its derivative is flat, and a one-form with
closed derivative of type (1,0) can be corrected by an exact form. Both pass
to extensions which are split by flat families of operators. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X]

/-- A representation with a closed equivariant one-form with values in the operators. -/
structure Coef (K : ClosedHermitianForm Γ X) where
  H : Type
  [nH : NormedAddCommGroup H]
  [sH : NormedSpace ℝ H]
  σ : Γ →* (H →L[ℝ] H)
  j : H →L[ℝ] H
  θ : X → K.E → K.E →L[ℝ] (H →L[ℝ] H)
  smooth : ∀ p, ContDiffOn ℝ ∞ (θ p) (ball 0 (K.r p))
  closed : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w, fderiv ℝ (θ p) x v w = fderiv ℝ (θ p) x w v

variable {K : ClosedHermitianForm Γ X}

namespace Coef
attribute [instance] nH sH

/-- The part of type (1,0) of the derivative of a function. -/
def d₀ (C : K.Coef) (τ : X → C.H) (p : X) (x v : K.E) : C.H :=
  dol₀ C.j (C.θ p) (fun y => τ (K.c p y)) x v

/-- The part of type (1,0) of the derivative of a one-form. -/
def d₁ (C : K.Coef) (ζ : K.E → K.E →L[ℝ] C.H) (p : X) (x v w : K.E) : C.H :=
  dol₁ C.j (C.θ p) ζ x v w

/-- The two properties of a system of coefficients. -/
structure Nice (C : K.Coef) : Prop where
  l0 : ∀ τ : X → C.H, K.Smooth τ → (∀ g p, τ (g • p) = C.σ g (τ p)) →
    (∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w, C.d₁ (K.slope τ p) p x v w = 0) →
      ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, C.d₀ τ p x v = 0
  l1 : ∀ ζ : K.Field fun g => C.σ g,
    (∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), Shut (C.d₁ (ζ.val p) p) x) →
      ∃ v : X → C.H, K.Smooth v ∧ (∀ g p, v (g • p) = C.σ g (v p)) ∧
        ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ a b,
          C.d₁ (fun y => ζ.val p y-K.slope v p y) p x a b = 0

section Basic
variable (C : K.Coef)

theorem slope_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {τ : X → V}
    (h : K.Smooth τ) (p : X) : ContDiffOn ℝ ∞ (K.slope τ p) (ball 0 (K.r p)) :=
  (h p).fderiv_of_isOpen isOpen_ball (by simp)

theorem slope_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {τ τ' : X → V}
    (h : K.Smooth τ) (h' : K.Smooth τ') (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    K.slope (fun p => τ p-τ' p) p x = K.slope τ p x-K.slope τ' p x :=
  fderiv_fun_sub ((h.at p hx).differentiableAt (by simp)) ((h'.at p hx).differentiableAt (by simp))

/-- A flat function has a derivative of the second kind. -/
theorem d₁_slope {τ : X → C.H} (sτ : K.Smooth τ) (p : X)
    (h : ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, C.d₀ τ p x v = 0) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v w : K.E) : C.d₁ (K.slope τ p) p x v w = 0 := by
  have e : ∀ v, (fun y => dol₀ C.j (C.θ p) (fun y => τ (K.c p y)) y v) =ᶠ[𝓝 x] fun _ => 0 := fun v => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using h y hy v
  refine (dol₁_d isOpen_ball (C.smooth p) (sτ p) (C.closed p) hx v w).trans ?_
  rw [(e v).fderiv_eq,(e w).fderiv_eq]
  simp

/-- The derivative of a function gives a closed form. -/
theorem shut_slope {τ : X → C.H} (sτ : K.Smooth τ) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) : Shut (C.d₁ (K.slope τ p) p) x :=
  shut_d isOpen_ball (C.smooth p) (sτ p) (C.closed p) hx
end Basic

/-- A flat family of operators between two systems of coefficients. -/
structure Op (C C' : K.Coef) where
  f : X → (C.H →L[ℝ] C'.H)
  smooth : K.Smooth f
  move : ∀ g p u, f (g • p) (C.σ g u) = C'.σ g (f p u)
  lin : ∀ p u, f p (C.j u) = C'.j (f p u)
  flat : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v u,
    (1/2 : ℝ) • (K.slope f p x v u-C'.j (K.slope f p x (turn K.E v) u))+
      C'.θ p x v (f (K.c p x) u) = f (K.c p x) (C.θ p x v u)

namespace Op
variable {C C' : K.Coef} (F : Op C C')

theorem app_smooth {τ : X → C.H} (sτ : K.Smooth τ) : K.Smooth fun p => F.f p (τ p) := fun p =>
  (F.smooth p).clm_apply (sτ p)

theorem app_equiv {τ : X → C.H} (eτ : ∀ g p, τ (g • p) = C.σ g (τ p)) (g : Γ) (p : X) :
    F.f (g • p) (τ (g • p)) = C'.σ g (F.f p (τ p)) := by rw [eτ,F.move]

/-- The family applied to a one-form. -/
def push (ζ : K.Field fun g => C.σ g) : K.Field fun g => C'.σ g where
  val p x := (F.f (K.c p x)).comp (ζ.val p x)
  smooth p := (F.smooth p).clm_comp (ζ.smooth p)
  law p q g y hy φ hφ hp e w := by
    change F.f (K.c q y) (ζ.val q y w) = C'.σ g (F.f (K.c p (φ y)) (ζ.val p (φ y) (fderiv ℝ φ y w)))
    rw [ζ.law p q g y hy φ hφ hp e,e.self_of_nhds,F.move]

theorem slope_app {τ : X → C.H} (sτ : K.Smooth τ) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) : K.slope (fun p => F.f p (τ p)) p x v =
      F.f (K.c p x) (K.slope τ p x v)+K.slope F.f p x v (τ (K.c p x)) :=
  congrArg (fun L : K.E →L[ℝ] C'.H => L v)
    ((has_at isOpen_ball (F.smooth p) hx).clm_apply (has_at isOpen_ball (sτ p) hx)).fderiv

/-- A flat family commutes with the operator on functions. -/
theorem app₀ {τ : X → C.H} (sτ : K.Smooth τ) (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p))
    (v : K.E) : C'.d₀ (fun p => F.f p (τ p)) p x v = F.f (K.c p x) (C.d₀ τ p x v) := by
  change (1/2 : ℝ) • (K.slope (fun p => F.f p (τ p)) p x v-
    C'.j (K.slope (fun p => F.f p (τ p)) p x (turn K.E v)))+C'.θ p x v (F.f (K.c p x) (τ (K.c p x))) =
      F.f (K.c p x) ((1/2 : ℝ) • (K.slope τ p x v-C.j (K.slope τ p x (turn K.E v)))+
        C.θ p x v (τ (K.c p x)))
  rw [F.slope_app sτ p hx,F.slope_app sτ p hx,map_add (F.f (K.c p x)),← F.flat p x hx,map_smul,
    map_sub,F.lin,map_add]
  module

/-- A flat family commutes with the operator on one-forms. -/
theorem app₁ (p : X) {ζ : K.E → K.E →L[ℝ] C.H} (sζ : ContDiffOn ℝ ∞ ζ (ball 0 (K.r p))) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v w : K.E) :
    C'.d₁ (fun y => (F.f (K.c p y)).comp (ζ y)) p x v w = F.f (K.c p x) (C.d₁ ζ p x v w) := by
  have e : ∀ v w, fderiv ℝ (fun y => (F.f (K.c p y)).comp (ζ y)) x v w =
      F.f (K.c p x) (fderiv ℝ ζ x v w)+K.slope F.f p x v (ζ x w) := fun v w =>
    mul_deriv (ContinuousLinearMap.id ℝ (C.H →L[ℝ] C'.H)) (F.smooth p) sζ isOpen_ball hx v w
  have f₁ := F.flat p x hx v (ζ x w)
  have f₂ := F.flat p x hx w (ζ x v)
  rw [d₁,d₁,dol₁,dol₁,e,e,e,e,map_add,map_sub (F.f (K.c p x)),← f₁,← f₂,map_smul]
  simp only [ContinuousLinearMap.comp_apply,map_add,map_sub,F.lin]
  module
end Op

/-- The two properties for an extension. -/
theorem Nice.ext {C₁ C C₂ : K.Coef} (I : Op C₁ C) (Q : Op C C₂) (S : Op C₂ C) (R : Op C C₁)
    {I₀ : C₁.H →L[ℝ] C.H} (hI : ∀ p, I.f p = I₀) {Q₀ : C.H →L[ℝ] C₂.H} (hQ : ∀ p, Q.f p = Q₀)
    (ri : ∀ p u, R.f p (I₀ u) = u) (qs : ∀ p u, Q₀ (S.f p u) = u)
    (sum : ∀ p u, I₀ (R.f p u)+S.f p (Q₀ u) = u) [Nonempty X] (h₁ : C₁.Nice) (h₂ : C₂.Nice) :
    C.Nice := by
  obtain ⟨p₀⟩ := ‹Nonempty X›
  have inj : Function.Injective I₀ := fun a b h => by rw [← ri p₀ a,h,ri]
  have im : ∀ g u, I₀ (C₁.σ g u) = C.σ g (I₀ u) := fun g u => by
    have := I.move g p₀ u
    rwa [hI,hI] at this
  have qm : ∀ g u, Q₀ (C.σ g u) = C₂.σ g (Q₀ u) := fun g u => by
    have := Q.move g p₀ u
    rwa [hQ,hQ] at this
  -- the constant families
  have iapp : ∀ p {ζ : K.E → K.E →L[ℝ] C₁.H}, ContDiffOn ℝ ∞ ζ (ball 0 (K.r p)) →
      ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w,
        C.d₁ (fun y => I₀.comp (ζ y)) p x v w = I₀ (C₁.d₁ ζ p x v w) := fun p ζ sζ x hx v w => by
    have := I.app₁ p sζ hx v w
    simp only [hI] at this
    exact this
  have qapp : ∀ p {ζ : K.E → K.E →L[ℝ] C.H}, ContDiffOn ℝ ∞ ζ (ball 0 (K.r p)) →
      ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w,
        C₂.d₁ (fun y => Q₀.comp (ζ y)) p x v w = Q₀ (C.d₁ ζ p x v w) := fun p ζ sζ x hx v w => by
    have := Q.app₁ p sζ hx v w
    simp only [hQ] at this
    exact this
  refine ⟨fun τ sτ eτ h => ?_,fun ζ h => ?_⟩
  · -- functions
    have s₂ : K.Smooth fun p => Q₀ (τ p) := sτ.map Q₀
    have a₂ := h₂.l0 (fun p => Q₀ (τ p)) s₂ (fun g p => by rw [eτ,qm]) fun p x hx v w => by
      refine (dol₁_congr isOpen_ball (fun y hy => slope_map Q₀ sτ p hy) hx v w).trans ?_
      exact (qapp p (slope_smooth sτ p) x hx v w).trans (by rw [h p x hx,map_zero])
    have s₁ : K.Smooth fun p => R.f p (τ p) := R.app_smooth sτ
    have sS : K.Smooth fun p => S.f p (Q₀ (τ p)) := S.app_smooth s₂
    have zS : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, C.d₀ (fun p => S.f p (Q₀ (τ p))) p x v = 0 :=
      fun p x hx v => by rw [S.app₀ s₂ p hx,a₂ p x hx,map_zero]
    have a₁ := h₁.l0 (fun p => R.f p (τ p)) s₁ (fun g p => R.app_equiv eτ g p) fun p x hx v w => by
      refine inj ?_
      rw [map_zero,← iapp p (slope_smooth s₁ p) x hx v w]
      have e : ∀ y ∈ ball (0 : K.E) (K.r p), I₀.comp (K.slope (fun p => R.f p (τ p)) p y) =
          K.slope τ p y-K.slope (fun p => S.f p (Q₀ (τ p))) p y := fun y hy => by
        rw [← slope_map I₀ s₁ p hy,← slope_sub sτ sS p hy]
        congr 1
        exact funext fun p => eq_sub_of_add_eq (sum p (τ p))
      refine (dol₁_congr isOpen_ball e hx v w).trans ?_
      rw [dol₁_sub isOpen_ball hx (slope_smooth sτ p) (slope_smooth sS p)]
      have b₁ := h p x hx v w
      have b₂ := C.d₁_slope sS p (zS p) hx v w
      rw [d₁] at b₁ b₂
      rw [b₁,b₂,sub_zero]
    intro p x hx v
    have e : ∀ y ∈ ball (0 : K.E) (K.r p), τ (K.c p y) =
        I₀ (R.f (K.c p y) (τ (K.c p y)))+S.f (K.c p y) (Q₀ (τ (K.c p y))) := fun y _ =>
      (sum _ _).symm
    have s₁' : K.Smooth fun p => I₀ (R.f p (τ p)) := s₁.map I₀
    refine (dol₀_congr isOpen_ball e hx v).trans ?_
    refine (dol₀_add isOpen_ball hx (s₁' p) (sS p) v).trans ?_
    have b₁ := I.app₀ s₁ p hx v
    simp only [hI] at b₁
    rw [a₁ p x hx,map_zero] at b₁
    have b₂ := zS p x hx v
    rw [d₀] at b₁ b₂
    rw [b₁,b₂,add_zero]
  · -- one-forms
    have h₂' : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), Shut (C₂.d₁ ((Q.push ζ).val p) p) x :=
      fun p x hx => by
        refine Shut.congr isOpen_ball (fun y hy a b => (Q.app₁ p (ζ.smooth p) hy a b).symm) hx ?_
        simp only [hQ]
        exact Shut.map Q₀ (dol₁_diff isOpen_ball (C.smooth p) (ζ.smooth p) hx) (h p x hx)
    obtain ⟨v₂,sv₂,ev₂,b₂⟩ := h₂.l1 (Q.push ζ) h₂'
    have su : K.Smooth fun p => S.f p (v₂ p) := S.app_smooth sv₂
    have eu := S.app_equiv ev₂
    let ζ₁ : K.Field fun g => C.σ g := ζ.sub (Affine.of_equiv su eu).d
    let ξ : K.Field fun g => C₁.σ g := R.push ζ₁
    -- the image in the quotient
    have q₁ : ∀ p, ∀ y ∈ ball (0 : K.E) (K.r p), Q₀.comp (ζ₁.val p y) =
        (Q.push ζ).val p y-K.slope v₂ p y := fun p y hy => by
      have e : Q₀.comp (K.slope (fun p => S.f p (v₂ p)) p y) = K.slope v₂ p y := by
        rw [← slope_map Q₀ su p hy]
        congr 1
        exact funext fun p => qs p (v₂ p)
      refine ContinuousLinearMap.ext fun w => ?_
      change Q₀ (ζ.val p y w-K.slope (fun p => S.f p (v₂ p)) p y w) =
        Q.f (K.c p y) (ζ.val p y w)-K.slope v₂ p y w
      rw [map_sub,hQ,← e]; rfl
    have sz₂ : ∀ p, ContDiffOn ℝ ∞ (fun y => (Q.push ζ).val p y-K.slope v₂ p y) (ball 0 (K.r p)) :=
      fun p => ((Q.push ζ).smooth p).sub (slope_smooth sv₂ p)
    have sS : ∀ p, ContDiffOn ℝ ∞ (fun y => (S.f (K.c p y)).comp
        ((Q.push ζ).val p y-K.slope v₂ p y)) (ball 0 (K.r p)) := fun p =>
      (S.smooth p).clm_comp (sz₂ p)
    have zS : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ a b, C.d₁ (fun y => (S.f (K.c p y)).comp
        ((Q.push ζ).val p y-K.slope v₂ p y)) p x a b = 0 := fun p x hx a b => by
      rw [S.app₁ p (sz₂ p) hx,b₂ p x hx,map_zero]
    have part : ∀ p, ∀ y ∈ ball (0 : K.E) (K.r p), ζ₁.val p y = I₀.comp (ξ.val p y)+
        (S.f (K.c p y)).comp ((Q.push ζ).val p y-K.slope v₂ p y) := fun p y hy => by
      rw [← q₁ p y hy]
      exact ContinuousLinearMap.ext fun w => (sum (K.c p y) (ζ₁.val p y w)).symm
    have iξ : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ a b,
        C.d₁ (ζ₁.val p) p x a b = I₀ (C₁.d₁ (ξ.val p) p x a b) := fun p x hx a b => by
      refine (dol₁_congr isOpen_ball (part p) hx a b).trans ?_
      rw [dol₁_add isOpen_ball hx (contDiffOn_const.clm_comp (ξ.smooth p)) (sS p)]
      have b₁ := iapp p (ξ.smooth p) x hx a b
      have b₂ := zS p x hx a b
      rw [d₁] at b₁ b₂
      rw [b₁,b₂,add_zero]
    have shut₁ : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), Shut (C.d₁ (ζ₁.val p) p) x := fun p x hx => by
      refine Shut.congr isOpen_ball (fun y hy a b => (dol₁_sub isOpen_ball hy (ζ.smooth p)
        (slope_smooth su p) a b).symm) hx (Shut.sub ?_ ?_ (h p x hx) (C.shut_slope su p hx))
      · exact dol₁_diff isOpen_ball (C.smooth p) (ζ.smooth p) hx
      · exact dol₁_diff isOpen_ball (C.smooth p) (slope_smooth su p) hx
    obtain ⟨v₁,sv₁,ev₁,b₁⟩ := h₁.l1 ξ fun p x hx =>
      Shut.of_map inj (dol₁_diff isOpen_ball (C₁.smooth p) (ξ.smooth p) hx)
        (Shut.congr isOpen_ball (fun y hy a b => iξ p y hy a b) hx (shut₁ p x hx))
    have si : K.Smooth fun p => I₀ (v₁ p) := sv₁.map I₀
    refine ⟨fun p => S.f p (v₂ p)+I₀ (v₁ p),fun p => (su p).add (si p),fun g p => ?_,
      fun p x hx a b => ?_⟩
    · change S.f (g • p) (v₂ (g • p))+I₀ (v₁ (g • p)) = C.σ g (S.f p (v₂ p)+I₀ (v₁ p))
      rw [eu,ev₁,im,map_add]
    · have e : ∀ y ∈ ball (0 : K.E) (K.r p), ζ.val p y-
          K.slope (fun p => S.f p (v₂ p)+I₀ (v₁ p)) p y = I₀.comp (ξ.val p y-K.slope v₁ p y)+
            (S.f (K.c p y)).comp ((Q.push ζ).val p y-K.slope v₂ p y) := fun y hy => by
        rw [slope_add su si p hy,slope_map I₀ sv₁ p hy,ContinuousLinearMap.comp_sub]
        have := part p y hy
        change ζ.val p y-K.slope (fun p => S.f p (v₂ p)) p y = _ at this
        rw [← sub_sub,this]; abel
      refine (dol₁_congr isOpen_ball e hx a b).trans ?_
      have sd : ContDiffOn ℝ ∞ (fun y => ξ.val p y-K.slope v₁ p y) (ball 0 (K.r p)) :=
        (ξ.smooth p).sub (slope_smooth sv₁ p)
      rw [dol₁_add isOpen_ball hx (contDiffOn_const.clm_comp sd) (sS p)]
      have c₁ := iapp p sd x hx a b
      rw [b₁ p x hx,map_zero] at c₁
      have c₂ := zS p x hx a b
      rw [d₁] at c₁ c₂
      rw [c₁,c₂,add_zero]
end Coef
end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
