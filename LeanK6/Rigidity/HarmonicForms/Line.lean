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

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LeanK6.Rigidity.SphereActions.Manifold

@[expose] public section

set_option autoImplicit false

/-! §4.1. A holomorphic map to the Riemann sphere lifts locally to nonzero
vectors in the plane. We use an affine coordinate centred at a given
point. For the projective metric, changing the centre preserves the
length of the normalized differential. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Line
open Topology Filter Module Set
open Spheres (quot scale)
open scoped ComplexConjugate ContDiff

/-- The determinant with a given vector of the plane. -/
def det₂ (a : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  a.1 • ContinuousLinearMap.snd ℂ ℂ ℂ-a.2 • ContinuousLinearMap.fst ℂ ℂ ℂ

/-- The hermitian product with a given vector of the plane. -/
def her (a : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  conj a.1 • ContinuousLinearMap.fst ℂ ℂ ℂ+conj a.2 • ContinuousLinearMap.snd ℂ ℂ ℂ

/-- The square of the length of a vector of the plane. -/
def len (a : ℂ × ℂ) : ℝ := ‖a.1‖^2+‖a.2‖^2

theorem det_apply (a s : ℂ × ℂ) : det₂ a s = a.1*s.2-a.2*s.1 := rfl
theorem her_apply (a s : ℂ × ℂ) : her a s = conj a.1*s.1+conj a.2*s.2 := rfl

theorem det_self (a : ℂ × ℂ) : det₂ a a = 0 := by rw [det_apply]; ring

theorem len_coe (a : ℂ × ℂ) : ((len a : ℝ) : ℂ) = conj a.1*a.1+conj a.2*a.2 := by
  rw [len,Complex.conj_mul',Complex.conj_mul']; push_cast; rfl

theorem her_self (a : ℂ × ℂ) : her a a = (len a : ℝ) := by rw [len_coe,her_apply]

theorem len_nonneg (a : ℂ × ℂ) : 0 ≤ len a := by unfold len; positivity

theorem len_pos {a : ℂ × ℂ} (h : a ≠ 0) : 0 < len a := by
  refine (len_nonneg a).lt_of_ne fun e => h ?_
  unfold len at e
  have h₁ : ‖a.1‖^2 = 0 := by nlinarith [sq_nonneg ‖a.1‖,sq_nonneg ‖a.2‖]
  have h₂ : ‖a.2‖^2 = 0 := by nlinarith [sq_nonneg ‖a.1‖,sq_nonneg ‖a.2‖]
  exact Prod.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₁))
    (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₂))

/-- The identity of Lagrange. -/
theorem lagrange (a s : ℂ × ℂ) : ‖det₂ a s‖^2+‖her a s‖^2 = len a*len s := by
  have h : (((‖det₂ a s‖^2+‖her a s‖^2 : ℝ)) : ℂ) = ((len a*len s : ℝ) : ℂ) := by
    push_cast
    rw [len_coe,len_coe,← Complex.conj_mul',← Complex.conj_mul',det_apply,her_apply]
    simp only [map_sub,map_add,map_mul,Complex.conj_conj]
    ring
  exact_mod_cast h

theorem wronski (a s u : ℂ × ℂ) :
    det₂ a u*her a s-det₂ a s*her a u = (len a : ℝ)*det₂ s u := by
  rw [len_coe,det_apply,det_apply,her_apply,her_apply,det_apply]; ring

/-- A vector of the plane on a given line. -/
def lft (x : OnePoint ℂ) : ℂ × ℂ := x.elim (1,0) fun z => (z,1)

theorem lft_ne (x : OnePoint ℂ) : lft x ≠ 0 := by
  induction x using OnePoint.rec with
  | infty => exact fun h => one_ne_zero (congrArg Prod.fst h)
  | coe z => exact fun h => one_ne_zero (congrArg Prod.snd h)

theorem lft_quot {s : ℂ × ℂ} (hs : s ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ lft (quot s.1 s.2) = c • s := by
  by_cases h : s.2 = 0
  · have h₁ : s.1 ≠ 0 := fun h' => hs (Prod.ext h' h)
    refine ⟨s.1⁻¹,inv_ne_zero h₁,?_⟩
    rw [quot,ite_eq_left h]
    exact Prod.ext (inv_mul_cancel₀ h₁).symm (by change (0 : ℂ) = s.1⁻¹*s.2; rw [h,mul_zero])
  · refine ⟨s.2⁻¹,inv_ne_zero h,?_⟩
    rw [Spheres.quot_of_ne h]
    exact Prod.ext (by change s.1/s.2 = s.2⁻¹*s.1; rw [div_eq_inv_mul]) (inv_mul_cancel₀ h).symm

theorem quot_lft (x : OnePoint ℂ) : quot (lft x).1 (lft x).2 = x := by
  induction x using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe z =>
    change quot z 1 = _
    rw [Spheres.quot_of_ne one_ne_zero,div_one]

/-- The affine coordinate of the Riemann sphere centred at the line of a vector. -/
def chi (a : ℂ × ℂ) (x : OnePoint ℂ) : ℂ := det₂ a (lft x)/her a (lft x)

theorem chi_quot (a : ℂ × ℂ) {s : ℂ × ℂ} (hs : s ≠ 0) :
    chi a (quot s.1 s.2) = det₂ a s/her a s := by
  obtain ⟨c,hc,e⟩ := lft_quot hs
  rw [chi,e,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hc]

theorem her_quot {a s : ℂ × ℂ} (hs : s ≠ 0) :
    her a (lft (quot s.1 s.2)) ≠ 0 ↔ her a s ≠ 0 := by
  obtain ⟨c,hc,e⟩ := lft_quot hs
  rw [e,map_smul,smul_eq_mul,mul_ne_zero_iff]
  exact and_iff_right hc

theorem chi_self (x : OnePoint ℂ) : chi (lft x) x = 0 := by rw [chi,det_self,zero_div]

theorem her_lft (x : OnePoint ℂ) : her (lft x) (lft x) ≠ 0 := by
  rw [her_self]
  exact_mod_cast (len_pos (lft_ne x)).ne'

section Maps
variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-- A local lift of a map to the Riemann sphere. -/
structure Lift (f : W → OnePoint ℂ) (z : W) (s : W → ℂ × ℂ) : Prop where
  smooth : ContDiffAt ℂ ω s z
  ne : s z ≠ 0
  eq : ∀ᶠ z' in 𝓝 z, f z' = quot (s z').1 (s z').2

/-- Holomorphic maps to the Riemann sphere. -/
def Holo (f : W → OnePoint ℂ) (z : W) : Prop := ∃ s, Lift f z s

theorem Holo.congr {f g : W → OnePoint ℂ} {z : W} (hf : Holo f z) (e : g =ᶠ[𝓝 z] f) : Holo g z := by
  obtain ⟨s,h⟩ := hf
  exact ⟨s,h.smooth,h.ne,by filter_upwards [e,h.eq] with z' h₁ h₂ using h₁.trans h₂⟩

theorem Holo.comp {f : W → OnePoint ℂ} {φ : V → W} {z : V} (hf : Holo f (φ z))
    (hφ : ContDiffAt ℂ ω φ z) : Holo (fun z => f (φ z)) z := by
  obtain ⟨s,h⟩ := hf
  exact ⟨fun z => s (φ z),h.smooth.comp z hφ,h.ne,hφ.continuousAt.eventually h.eq⟩

theorem holo_const (x : OnePoint ℂ) (z : W) : Holo (fun _ => x) z :=
  ⟨fun _ => lft x,contDiffAt_const,lft_ne x,Eventually.of_forall fun _ => (quot_lft x).symm⟩

theorem scale_quot (u : ℂˣ) (a b : ℂ) : scale u (quot a b) = quot (u*a) b := by
  by_cases h : b = 0
  · rw [quot,ite_eq_left h,quot,ite_eq_left h]; rfl
  · rw [Spheres.quot_of_ne h,Spheres.quot_of_ne h,Spheres.scale_coe,mul_div_assoc]

theorem Lift.scale {f : W → OnePoint ℂ} {z : W} {s : W → ℂ × ℂ} (h : Lift f z s) (u : ℂˣ) :
    Lift (fun z => scale u (f z)) z fun z => (u*(s z).1,(s z).2) where
  smooth := (contDiffAt_const.mul h.smooth.fst).prodMk h.smooth.snd
  ne e := by
    have e₁ : (u : ℂ)*(s z).1 = 0 := congrArg Prod.fst e
    have e₂ : (s z).2 = 0 := congrArg Prod.snd e
    exact h.ne (Prod.ext ((mul_eq_zero.mp e₁).resolve_left u.ne_zero) e₂)
  eq := by
    filter_upwards [h.eq] with z' hz
    rw [hz,scale_quot]

theorem Holo.scale {f : W → OnePoint ℂ} {z : W} (h : Holo f z) (u : ℂˣ) :
    Holo (fun z => scale u (f z)) z := ⟨_,h.choose_spec.scale u⟩

namespace Lift
variable {f : W → OnePoint ℂ} {z : W} {s : W → ℂ × ℂ} (h : Lift f z s) {a : ℂ × ℂ}
include h

theorem near : ∀ᶠ z' in 𝓝 z, Lift f z' s := by
  filter_upwards [h.smooth.eventually (by simp),h.smooth.continuousAt.eventually_ne h.ne,
    h.eq.eventually_nhds] with z' h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

theorem off_iff : her a (lft (f z)) ≠ 0 ↔ her a (s z) ≠ 0 := by
  rw [h.eq.self_of_nhds]; exact her_quot h.ne

theorem chi_eq : (fun z' => chi a (f z')) =ᶠ[𝓝 z] fun z' => det₂ a (s z')/her a (s z') := by
  filter_upwards [h.eq,h.smooth.continuousAt.eventually_ne h.ne] with z' h₁ h₂
  rw [h₁,chi_quot a h₂]

theorem chi_at : chi a (f z) = det₂ a (s z)/her a (s z) := h.chi_eq.self_of_nhds

theorem chi_smooth (ha : her a (lft (f z)) ≠ 0) : ContDiffAt ℂ ω (fun z' => chi a (f z')) z :=
  (((det₂ a).contDiff.contDiffAt.comp z h.smooth).div ((her a).contDiff.contDiffAt.comp z h.smooth)
    (h.off_iff.mp ha)).congr_of_eventuallyEq h.chi_eq

theorem chi_deriv (ha : her a (lft (f z)) ≠ 0) (v : W) :
    fderiv ℂ (fun z' => chi a (f z')) z v =
      (len a : ℝ)*det₂ (s z) (fderiv ℂ s z v)/her a (s z)^2 := by
  have ne := h.off_iff.mp ha
  have d := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have d₁ : HasFDerivAt (fun z' => det₂ a (s z')) ((det₂ a).comp (fderiv ℂ s z)) z :=
    (det₂ a).hasFDerivAt.comp z d
  have d₂ : HasFDerivAt (fun z' => her a (s z')) ((her a).comp (fderiv ℂ s z)) z :=
    (her a).hasFDerivAt.comp z d
  have e : (fun z' => det₂ a (s z')) =ᶠ[𝓝 z] fun z' => chi a (f z')*her a (s z') := by
    filter_upwards [h.chi_eq (a := a),h.smooth.continuousAt.eventually
      ((her a).continuous.continuousAt.eventually_ne ne)] with z' h₁ h₂
    rw [h₁,div_mul_cancel₀ _ h₂]
  have d₃ := (((h.chi_smooth ha).differentiableAt (by simp)).hasFDerivAt).mul d₂
  have k := congrArg (fun l : W →L[ℂ] ℂ => l v) ((d₁.congr_of_eventuallyEq e.symm).unique d₃)
  change det₂ a (fderiv ℂ s z v) = chi a (f z)*her a (fderiv ℂ s z v)+
    her a (s z)*fderiv ℂ (fun z' => chi a (f z')) z v at k
  rw [h.chi_at] at k
  have w := wronski a (s z) (fderiv ℂ s z v)
  rw [eq_div_iff (pow_ne_zero 2 ne),← w,k]
  field_simp
  ring
end Lift

/-- The differential of a map to the Riemann sphere, in the coordinate
with a given centre, divided by the factor of the metric. -/
def speed (a : ℂ × ℂ) (f : W → OnePoint ℂ) (z : W) : W →L[ℂ] ℂ :=
  ((1+‖chi a (f z)‖^2 : ℝ)⁻¹ : ℂ) • fderiv ℂ (fun z' => chi a (f z')) z

theorem speed_apply (a : ℂ × ℂ) (f : W → OnePoint ℂ) (z v : W) : speed a f z v =
    ((1+‖chi a (f z)‖^2 : ℝ)⁻¹ : ℂ)*fderiv ℂ (fun z' => chi a (f z')) z v := rfl

theorem Lift.speed_eq {f : W → OnePoint ℂ} {z : W} {s : W → ℂ × ℂ} (h : Lift f z s) {a : ℂ × ℂ}
    (ha : her a (lft (f z)) ≠ 0) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ v, speed a f z v =
      θ*(det₂ (s z) (fderiv ℂ s z v)/(len (s z) : ℝ)) := by
  have ne := h.off_iff.mp ha
  have a0 : a ≠ 0 := by
    rintro rfl
    exact ne (by rw [her_apply]; simp)
  have la : ((len a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (len_pos a0).ne'
  have ls : ((len (s z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (len_pos h.ne).ne'
  have n0 : ((‖her a (s z)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ne
  refine ⟨(‖her a (s z)‖ : ℂ)^2/her a (s z)^2,?_,fun v => ?_⟩
  · rw [norm_div,norm_pow,norm_pow,Complex.norm_real,norm_norm]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))
  · rw [speed_apply,h.chi_deriv ha,h.chi_at]
    have l := lagrange a (s z)
    have k : (1+‖det₂ a (s z)/her a (s z)‖^2 : ℝ) = len a*len (s z)/‖her a (s z)‖^2 := by
      rw [← l,norm_div,div_pow,add_div,div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)),add_comm]
    rw [k]
    push_cast
    field_simp

/-- The differentials in two coordinates differ by a phase. -/
theorem speed_change {f f' : W → OnePoint ℂ} {z : W} (hf : Holo f z) {u : ℂˣ}
    (hu : ‖(u : ℂ)‖ = 1) (e : f' =ᶠ[𝓝 z] fun z => Spheres.scale u (f z)) {a a' : ℂ × ℂ}
    (ha : her a (lft (f z)) ≠ 0) (ha' : her a' (lft (f' z)) ≠ 0) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ v, speed a' f' z v = θ*speed a f z v := by
  obtain ⟨s,h⟩ := hf
  have h' : Lift f' z fun z => (u*(s z).1,(s z).2) :=
    ⟨(h.scale u).smooth,(h.scale u).ne,e.trans (h.scale u).eq⟩
  obtain ⟨θ,hθ,e₁⟩ := h.speed_eq ha
  obtain ⟨θ',hθ',e₂⟩ := h'.speed_eq ha'
  have θ0 : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero)
  refine ⟨θ'*u/θ,by rw [norm_div,norm_mul,hθ',hu,hθ]; norm_num,fun v => ?_⟩
  have d := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have d' : HasFDerivAt (fun z => ((u : ℂ)*(s z).1,(s z).2))
      (((u : ℂ) • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ s z)).prod
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ s z))) z :=
    (d.fst.const_mul (u : ℂ)).prodMk d.snd
  have l : len (u*(s z).1,(s z).2) = len (s z) := by
    change ‖(u : ℂ)*(s z).1‖^2+‖(s z).2‖^2 = _
    rw [norm_mul,hu,one_mul]; rfl
  rw [e₁,e₂,d'.fderiv,l]
  change θ'*(((u*(s z).1)*(fderiv ℂ s z v).2-(s z).2*(u*(fderiv ℂ s z v).1))/_) = _
  rw [det_apply]
  field_simp

/-- The chain rule. -/
theorem speed_comp {f : W → OnePoint ℂ} {φ : V → W} {z : V} (hf : Holo f (φ z))
    (hφ : DifferentiableAt ℂ φ z) {a : ℂ × ℂ} (ha : her a (lft (f (φ z))) ≠ 0) (v : V) :
    speed a (fun z => f (φ z)) z v = speed a f (φ z) (fderiv ℂ φ z v) := by
  obtain ⟨s,h⟩ := hf
  have d := ((h.chi_smooth ha).differentiableAt (by simp)).hasFDerivAt.comp z hφ.hasFDerivAt
  rw [speed_apply,speed_apply]
  exact congrArg (fun l : V →L[ℂ] ℂ => ((1+‖chi a (f (φ z))‖^2 : ℝ)⁻¹ : ℂ)*l v) d.fderiv
end Maps

end LeanK6.PeriodMaps.Harmonic.Line
end
