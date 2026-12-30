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

public import LeanK6.Rigidity.HarmonicForms.Hop

@[expose] public section

set_option autoImplicit false

/-! §4.1. The part of type (1,0) of a connection, read in a chart. The
operator is the part of type (1,0) of the derivative plus a closed one-form
with values in the operators, so that it anticommutes with the exterior
derivative. The multiplication by the imaginary unit on the values is an
operator `j`; its two choices give the two types. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Dol
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {H H' H₁ H₂ : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H']
  [NormedSpace ℝ H'] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂]
  [NormedSpace ℝ H₂]

/-- The part of type (1,0) of the derivative of a function, with a one-form. -/
def dol₀ (j : H →L[ℝ] H) (θ : W → W →L[ℝ] (H →L[ℝ] H)) (τ : W → H) (x v : W) : H :=
  (1/2 : ℝ) • (fderiv ℝ τ x v-j (fderiv ℝ τ x (turn W v)))+θ x v (τ x)

/-- The part of type (1,0) of the derivative of a one-form, with a one-form. -/
def dol₁ (j : H →L[ℝ] H) (θ : W → W →L[ℝ] (H →L[ℝ] H)) (ζ : W → W →L[ℝ] H) (x v w : W) : H :=
  (1/2 : ℝ) • (fderiv ℝ ζ x v w-fderiv ℝ ζ x w v-
    j (fderiv ℝ ζ x (turn W v) w-fderiv ℝ ζ x (turn W w) v))+(θ x v (ζ x w)-θ x w (ζ x v))

/-- The two-form is closed at a point. -/
def Shut (ψ : W → W → W → H) (x : W) : Prop := ∀ u v w,
  fderiv ℝ (fun y => ψ y v w) x u+fderiv ℝ (fun y => ψ y w u) x v+fderiv ℝ (fun y => ψ y u v) x w = 0

variable {j : H →L[ℝ] H} {θ : W → W →L[ℝ] (H →L[ℝ] H)} {τ τ' : W → H} {ζ ζ' : W → W →L[ℝ] H}
  {ψ ψ' : W → W → W → H} {O : Set W} {x : W}

theorem has_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : W → V} (oO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hx : x ∈ O) : HasFDerivAt f (fderiv ℝ f x) x :=
  ((hf.contDiffAt (oO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

theorem dol₀_congr (oO : IsOpen O) (h : ∀ y ∈ O, τ y = τ' y) (hx : x ∈ O) (v : W) :
    dol₀ j θ τ x v = dol₀ j θ τ' x v := by
  have e : τ =ᶠ[𝓝 x] τ' := by filter_upwards [oO.mem_nhds hx] with y hy using h y hy
  rw [dol₀,dol₀,e.fderiv_eq,h x hx]

theorem dol₁_congr (oO : IsOpen O) (h : ∀ y ∈ O, ζ y = ζ' y) (hx : x ∈ O) (v w : W) :
    dol₁ j θ ζ x v w = dol₁ j θ ζ' x v w := by
  have e : ζ =ᶠ[𝓝 x] ζ' := by filter_upwards [oO.mem_nhds hx] with y hy using h y hy
  rw [dol₁,dol₁,e.fderiv_eq,h x hx]

theorem Shut.congr (oO : IsOpen O) (h : ∀ y ∈ O, ∀ v w, ψ y v w = ψ' y v w) (hx : x ∈ O)
    (hψ : Shut ψ x) : Shut ψ' x := fun u v w => by
  have e : ∀ v w, (fun y => ψ y v w) =ᶠ[𝓝 x] fun y => ψ' y v w := fun v w => by
    filter_upwards [oO.mem_nhds hx] with y hy using h y hy v w
  have := hψ u v w
  rwa [(e v w).fderiv_eq,(e w u).fderiv_eq,(e u v).fderiv_eq] at this

theorem Shut.zero : Shut (fun _ _ _ => (0 : H)) x := fun u v w => by simp

theorem Shut.sub (h₁ : ∀ v w, DifferentiableAt ℝ (fun y => ψ y v w) x)
    (h₂ : ∀ v w, DifferentiableAt ℝ (fun y => ψ' y v w) x) (hψ : Shut ψ x) (hψ' : Shut ψ' x) :
    Shut (fun y v w => ψ y v w-ψ' y v w) x := fun u v w => by
  have a := hψ u v w
  have b := hψ' u v w
  rw [fderiv_fun_sub (h₁ v w) (h₂ v w),fderiv_fun_sub (h₁ w u) (h₂ w u),
    fderiv_fun_sub (h₁ u v) (h₂ u v),sub_apply,sub_apply,sub_apply]
  calc _ = (fderiv ℝ (fun y => ψ y v w) x u+fderiv ℝ (fun y => ψ y w u) x v+
        fderiv ℝ (fun y => ψ y u v) x w)-(fderiv ℝ (fun y => ψ' y v w) x u+
          fderiv ℝ (fun y => ψ' y w u) x v+fderiv ℝ (fun y => ψ' y u v) x w) := by abel
    _ = 0 := by rw [a,b,sub_zero]

/-- A linear map with a left inverse detects closed forms. -/
theorem Shut.of_map {T : H →L[ℝ] H'} (inj : Function.Injective T)
    (h : ∀ v w, DifferentiableAt ℝ (fun y => ψ y v w) x) (hψ : Shut (fun y v w => T (ψ y v w)) x) :
    Shut ψ x := fun u v w => by
  have e : ∀ v w u, fderiv ℝ (fun y => T (ψ y v w)) x u = T (fderiv ℝ (fun y => ψ y v w) x u) :=
    fun v w u => congrArg (fun L : W →L[ℝ] H' => L u) (T.hasFDerivAt.comp x (h v w).hasFDerivAt).fderiv
  have := hψ u v w
  rw [e,e,e,← map_add,← map_add] at this
  exact inj (this.trans (map_zero T).symm)

theorem Shut.map (T : H →L[ℝ] H') (h : ∀ v w, DifferentiableAt ℝ (fun y => ψ y v w) x)
    (hψ : Shut ψ x) : Shut (fun y v w => T (ψ y v w)) x := fun u v w => by
  have e : ∀ v w u, fderiv ℝ (fun y => T (ψ y v w)) x u = T (fderiv ℝ (fun y => ψ y v w) x u) :=
    fun v w u => congrArg (fun L : W →L[ℝ] H' => L u) (T.hasFDerivAt.comp x (h v w).hasFDerivAt).fderiv
  rw [e,e,e,← map_add,← map_add,hψ u v w,map_zero]

theorem dol₁_smooth (oO : IsOpen O) (sθ : ContDiffOn ℝ ∞ θ O) (sζ : ContDiffOn ℝ ∞ ζ O) (v w : W) :
    ContDiffOn ℝ ∞ (fun y => dol₁ j θ ζ y v w) O := by
  have d : ContDiffOn ℝ ∞ (fderiv ℝ ζ) O := sζ.fderiv_of_isOpen oO (by simp)
  have a : ∀ v w : W, ContDiffOn ℝ ∞ (fun y => fderiv ℝ ζ y v w) O := fun v w =>
    (d.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have b : ∀ v w : W, ContDiffOn ℝ ∞ (fun y => θ y v (ζ y w)) O := fun v w =>
    (sθ.clm_apply contDiffOn_const).clm_apply (sζ.clm_apply contDiffOn_const)
  exact ((((a v w).sub (a w v)).sub (j.contDiff.comp_contDiffOn
    ((a (turn W v) w).sub (a (turn W w) v)))).const_smul (1/2 : ℝ)).add ((b v w).sub (b w v))

theorem dol₁_diff (oO : IsOpen O) (sθ : ContDiffOn ℝ ∞ θ O) (sζ : ContDiffOn ℝ ∞ ζ O) (hx : x ∈ O)
    (v w : W) : DifferentiableAt ℝ (fun y => dol₁ j θ ζ y v w) x :=
  (has_at oO (dol₁_smooth oO sθ sζ v w) hx).differentiableAt

theorem dol₀_smooth (oO : IsOpen O) (sθ : ContDiffOn ℝ ∞ θ O) (sτ : ContDiffOn ℝ ∞ τ O) (v : W) :
    ContDiffOn ℝ ∞ (fun y => dol₀ j θ τ y v) O := by
  have d : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := sτ.fderiv_of_isOpen oO (by simp)
  have a : ∀ v : W, ContDiffOn ℝ ∞ (fun y => fderiv ℝ τ y v) O := fun v =>
    d.clm_apply contDiffOn_const
  exact (((a v).sub (j.contDiff.comp_contDiffOn (a (turn W v)))).const_smul (1/2 : ℝ)).add
    ((sθ.clm_apply contDiffOn_const).clm_apply sτ)

section Linear
variable (oO : IsOpen O) (hx : x ∈ O)
include oO hx

theorem dol₀_sub (h : ContDiffOn ℝ ∞ τ O) (h' : ContDiffOn ℝ ∞ τ' O) (v : W) :
    dol₀ j θ (fun y => τ y-τ' y) x v = dol₀ j θ τ x v-dol₀ j θ τ' x v := by
  rw [dol₀,dol₀,dol₀,((has_at oO h hx).fun_sub (has_at oO h' hx)).fderiv]
  simp only [sub_apply,map_sub]
  module

theorem dol₀_add (h : ContDiffOn ℝ ∞ τ O) (h' : ContDiffOn ℝ ∞ τ' O) (v : W) :
    dol₀ j θ (fun y => τ y+τ' y) x v = dol₀ j θ τ x v+dol₀ j θ τ' x v := by
  rw [dol₀,dol₀,dol₀,((has_at oO h hx).fun_add (has_at oO h' hx)).fderiv]
  simp only [add_apply,map_add]
  module

theorem dol₁_sub (h : ContDiffOn ℝ ∞ ζ O) (h' : ContDiffOn ℝ ∞ ζ' O) (v w : W) :
    dol₁ j θ (fun y => ζ y-ζ' y) x v w = dol₁ j θ ζ x v w-dol₁ j θ ζ' x v w := by
  rw [dol₁,dol₁,dol₁,((has_at oO h hx).fun_sub (has_at oO h' hx)).fderiv]
  simp only [sub_apply,map_sub]
  module

theorem dol₁_add (h : ContDiffOn ℝ ∞ ζ O) (h' : ContDiffOn ℝ ∞ ζ' O) (v w : W) :
    dol₁ j θ (fun y => ζ y+ζ' y) x v w = dol₁ j θ ζ x v w+dol₁ j θ ζ' x v w := by
  rw [dol₁,dol₁,dol₁,((has_at oO h hx).fun_add (has_at oO h' hx)).fderiv]
  simp only [add_apply,map_add,map_sub]
  module
end Linear

section Product
variable {j₁ : H₁ →L[ℝ] H₁} {j₂ : H₂ →L[ℝ] H₂} {θ₁ : W → W →L[ℝ] (H₁ →L[ℝ] H₁)}
  {θ₂ : W → W →L[ℝ] (H₂ →L[ℝ] H₂)} (m : H₁ →L[ℝ] H₂ →L[ℝ] H)
  (h₁ : ∀ a b, m (j₁ a) b = j (m a b)) (h₂ : ∀ a b, m a (j₂ b) = j (m a b))
  (hθ : ∀ v a b, θ x v (m a b) = m (θ₁ x v a) b+m a (θ₂ x v b))
  (oO : IsOpen O) (hx : x ∈ O)

include h₁ h₂ hθ oO hx in
/-- The rule for the product of two functions. -/
theorem dol₀_mul {σ : W → H₁} {τ : W → H₂} (hσ : ContDiffOn ℝ ∞ σ O) (hτ : ContDiffOn ℝ ∞ τ O)
    (v : W) : dol₀ j θ (fun y => m (σ y) (τ y)) x v =
      m (dol₀ j₁ θ₁ σ x v) (τ x)+m (σ x) (dol₀ j₂ θ₂ τ x v) := by
  have d := m.hasFDerivAt_of_bilinear (has_at oO hσ hx) (has_at oO hτ hx)
  have e : ∀ v, fderiv ℝ (fun y => m (σ y) (τ y)) x v =
      m (σ x) (fderiv ℝ τ x v)+m (fderiv ℝ σ x v) (τ x) := fun v =>
    congrArg (fun L : W →L[ℝ] H => L v) d.fderiv
  rw [dol₀,dol₀,dol₀,e,e,hθ]
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,h₁,h₂]
  module

theorem mul_deriv {σ : W → H₁} {ζ : W → W →L[ℝ] H₂} (hσ : ContDiffOn ℝ ∞ σ O)
    (hζ : ContDiffOn ℝ ∞ ζ O) (oO : IsOpen O) (hx : x ∈ O) (v w : W) :
    fderiv ℝ (fun y => (m (σ y)).comp (ζ y)) x v w =
      m (σ x) (fderiv ℝ ζ x v w)+m (fderiv ℝ σ x v) (ζ x w) := by
  have d := (m.hasFDerivAt.comp x (has_at oO hσ hx)).clm_comp (has_at oO hζ hx)
  exact congrArg (fun L : W →L[ℝ] W →L[ℝ] H => L v w) d.fderiv

theorem mul_deriv' {σ : W → W →L[ℝ] H₁} {τ : W → H₂} (hσ : ContDiffOn ℝ ∞ σ O)
    (hτ : ContDiffOn ℝ ∞ τ O) (oO : IsOpen O) (hx : x ∈ O) (v w : W) :
    fderiv ℝ (fun y => (m.flip (τ y)).comp (σ y)) x v w =
      m (fderiv ℝ σ x v w) (τ x)+m (σ x w) (fderiv ℝ τ x v) :=
  mul_deriv m.flip hτ hσ oO hx v w

include h₁ h₂ hθ oO hx in
/-- The rule for the product of a function and a one-form. -/
theorem dol₁_mul {σ : W → H₁} {ζ : W → W →L[ℝ] H₂} (hσ : ContDiffOn ℝ ∞ σ O)
    (hζ : ContDiffOn ℝ ∞ ζ O) (v w : W) : dol₁ j θ (fun y => (m (σ y)).comp (ζ y)) x v w =
      m (dol₀ j₁ θ₁ σ x v) (ζ x w)-m (dol₀ j₁ θ₁ σ x w) (ζ x v)+m (σ x) (dol₁ j₂ θ₂ ζ x v w) := by
  simp only [dol₁,dol₀,mul_deriv m hσ hζ oO hx,ContinuousLinearMap.comp_apply,hθ,map_add,map_sub,
    map_smul,add_apply,sub_apply,smul_apply,h₁,h₂]
  module

include h₁ h₂ hθ oO hx in
/-- The rule for the product of a one-form and a function. -/
theorem dol₁_mul' {ζ : W → W →L[ℝ] H₁} {τ : W → H₂} (hζ : ContDiffOn ℝ ∞ ζ O)
    (hτ : ContDiffOn ℝ ∞ τ O) (v w : W) : dol₁ j θ (fun y => (m.flip (τ y)).comp (ζ y)) x v w =
      m (dol₁ j₁ θ₁ ζ x v w) (τ x)-(m (ζ x v) (dol₀ j₂ θ₂ τ x w)-m (ζ x w) (dol₀ j₂ θ₂ τ x v)) := by
  simp only [dol₁,dol₀,mul_deriv' m hζ hτ oO hx,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,hθ,map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,h₁,h₂]
  module
end Product

section Constant
variable {j' : H' →L[ℝ] H'} {θ' : W → W →L[ℝ] (H' →L[ℝ] H')} (T : H →L[ℝ] H')
  (hj : ∀ a, T (j a) = j' (T a)) (hθ : ∀ v a, T (θ x v a) = θ' x v (T a))
  (oO : IsOpen O) (hx : x ∈ O)
include hj hθ oO hx

theorem dol₀_map (hτ : ContDiffOn ℝ ∞ τ O) (v : W) :
    dol₀ j' θ' (fun y => T (τ y)) x v = T (dol₀ j θ τ x v) := by
  have e : ∀ v, fderiv ℝ (fun y => T (τ y)) x v = T (fderiv ℝ τ x v) := fun v =>
    congrArg (fun L : W →L[ℝ] H' => L v) (T.hasFDerivAt.comp x (has_at oO hτ hx)).fderiv
  rw [dol₀,dol₀,e,e,map_add,map_smul,map_sub,hj,hθ]

theorem dol₁_map (hζ : ContDiffOn ℝ ∞ ζ O) (v w : W) :
    dol₁ j' θ' (fun y => T.comp (ζ y)) x v w = T (dol₁ j θ ζ x v w) := by
  have e : ∀ v w, fderiv ℝ (fun y => T.comp (ζ y)) x v w = T (fderiv ℝ ζ x v w) := fun v w =>
    congrArg (fun L : W →L[ℝ] W →L[ℝ] H' => L v w)
      ((ContinuousLinearMap.compL ℝ W H H' T).hasFDerivAt.comp x (has_at oO hζ hx)).fderiv
  simp only [dol₁,e,map_add,map_smul,map_sub,hj,hθ,ContinuousLinearMap.comp_apply]
end Constant

section Square
variable (oO : IsOpen O) (sθ : ContDiffOn ℝ ∞ θ O) (sτ : ContDiffOn ℝ ∞ τ O)
  (cθ : ∀ x ∈ O, ∀ v w, fderiv ℝ θ x v w = fderiv ℝ θ x w v)
include oO sθ sτ

/-- The derivative of the part of type (1,0). -/
theorem dol₀_deriv (hx : x ∈ O) (u w : W) : fderiv ℝ (fun y => dol₀ j θ τ y w) x u =
    (1/2 : ℝ) • (hess τ x u w-j (hess τ x u (turn W w)))+
      (fderiv ℝ θ x u w (τ x)+θ x w (fderiv ℝ τ x u)) := by
  have dd : HasFDerivAt (fderiv ℝ τ) (hess τ x) x := hess_deriv (at_two oO sτ hx)
  have c : ∀ w : W, HasFDerivAt (fun _ : W => w) (0 : W →L[ℝ] W) x := fun w => hasFDerivAt_const w x
  have a : ∀ w : W, HasFDerivAt (fun y => fderiv ℝ τ y w) _ x := fun w => dd.clm_apply (c w)
  have b := ((has_at oO sθ hx).clm_apply (c w)).clm_apply (has_at oO sτ hx)
  have d := (((a w).fun_sub (j.hasFDerivAt.comp x (a (turn W w)))).fun_const_smul (1/2 : ℝ)).fun_add b
  have e : (fun y => dol₀ j θ τ y w) = fun y => (1/2 : ℝ) • (fderiv ℝ τ y w-
    (⇑j ∘ fun y => fderiv ℝ τ y (turn W w)) y)+θ y w (τ y) := rfl
  rw [e,d.fderiv]
  simp only [add_apply,smul_apply,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add]
  abel

include cθ

/-- The operator anticommutes with the exterior derivative. -/
theorem dol₁_d (hx : x ∈ O) (v w : W) : dol₁ j θ (fderiv ℝ τ) x v w =
    fderiv ℝ (fun y => dol₀ j θ τ y v) x w-fderiv ℝ (fun y => dol₀ j θ τ y w) x v := by
  have s := fun v w => hess_symm (at_two oO sτ hx) v w
  rw [dol₀_deriv oO sθ sτ hx,dol₀_deriv oO sθ sτ hx,dol₁]
  change (1/2 : ℝ) • (hess τ x v w-hess τ x w v-j (hess τ x (turn W v) w-hess τ x (turn W w) v))+
    (θ x v (fderiv ℝ τ x w)-θ x w (fderiv ℝ τ x v)) = _
  rw [s (turn W v) w,s (turn W w) v,s v w,cθ x hx v w,map_sub]
  module

/-- The image of an exact form is closed. -/
theorem shut_d (hx : x ∈ O) : Shut (dol₁ j θ (fderiv ℝ τ)) x := fun u v w => by
  let η : W → W → H := fun w y => dol₀ j θ τ y w
  have sη : ∀ w, ContDiffOn ℝ ∞ (η w) O := fun w => dol₀_smooth oO sθ sτ w
  have a : ∀ v w, HasFDerivAt (fun y => fderiv ℝ (η v) y w)
      ((ContinuousLinearMap.apply ℝ H w).comp (hess (η v) x)) x := fun v w =>
    (ContinuousLinearMap.apply ℝ H w).hasFDerivAt.comp x (hess_deriv (at_two oO (sη v) hx))
  have e : ∀ v w u, fderiv ℝ (fun y => dol₁ j θ (fderiv ℝ τ) y v w) x u =
      hess (η v) x u w-hess (η w) x u v := fun v w u => by
    have e' : (fun y => dol₁ j θ (fderiv ℝ τ) y v w) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (η v) y w-fderiv ℝ (η w) y v := by
      filter_upwards [oO.mem_nhds hx] with y hy using dol₁_d oO sθ sτ cθ hy v w
    rw [e'.fderiv_eq,((a v w).fun_sub (a w v)).fderiv]; rfl
  have s := fun v u w => hess_symm (at_two oO (sη v) hx) u w
  rw [e,e,e,s v u w,s w u v,s u v w]
  abel
end Square
end Dol

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
