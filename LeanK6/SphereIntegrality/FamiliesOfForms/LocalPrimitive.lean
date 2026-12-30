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
public import LeanK6.SphereIntegrality.WeightProfiles.Powers

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped Classical
open Finset Metric Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable (A : FormFamily E) {x y p : E}
variable {F : A.Values ℂ}

def subfamily (x : E) (i : A.ι x) (y : E) :=
  Finset.univ.filter fun j => A.classOf x y j = i

def mean (x : E) (i : A.ι x) (F : A.Values ℂ) (y : E) : ℂ :=
  avg (A.m y) (A.subfamily x i y) (F y)

def Estimate (F : A.Values ℂ) (x : E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ i j, A.classOf x y i = A.classOf x y j →
    ‖F y i - F y j‖ ≤ C * ‖y-x‖ * ‖A.ξ y i - A.ξ y j‖

def LocalPrimitive (F : A.Values ℂ) (x : E) : Prop :=
  (∀ i, HasStrictFDerivAt (A.mean x i F) (A.ξ x i) x) ∧ A.Estimate F x

def IntegrableAt (p : E) : Prop := ∃ F, ∀ᶠ x in 𝓝 p, A.LocalPrimitive F x

end FormFamily

def blend (δ : ℝ) : ℂ →L[ℝ] ℝ := Complex.reCLM + δ • Complex.imCLM

theorem blend_avg {ι : Type} (m : ι → ℕ) (s : Finset ι) (g : ι → ℂ) (δ : ℝ) :
    blend δ (avg m s g) = avg m s (fun i => blend δ (g i)) := by
  simp only [avg.apply,map_smul,map_sum]

open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}
open Chart

theorem Deriv.of_chart [∀ u, Subsingleton (D.chart u).G] {p : X} {z : D.E} (h : z ∈ ball 0 (D.r p)) {f : X → ℝ} {d : Covec D.E}
    (l : HasStrictFDerivAt (f ∘ D.c p) (d.comp (atPoint D p z)) z) :
    Deriv D f d (D.c p z) := by
  let _ := D.top
  have q : ∀ᶠ y in 𝓝 (D.c p z), f y = (f ∘ D.c p) (back D p y) :=
    (back_near h).mono fun y k => (congrArg f k.2).symm
  have b := Bump.local_deriv h l q
  have k := ((b.in_chart h).hasFDerivAt.unique l.hasFDerivAt)
  have e : (d.comp (atPoint D p z)).comp (diff D p 1 (D.c p z) 0) = d := by
    ext v
    obtain ⟨w,rfl⟩ := (at_point h).1 v
    exact congrArg (fun α : Covec _ => α w) k
  rwa [e] at b

theorem Chart.inverse_lip [∀ u, Subsingleton (D.chart u).G] {p : X} {z : D.E} (h : z ∈ ball 0 (D.r p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 z, ‖y-z‖ ≤ C * ‖back D (D.c p z) (D.c p y)‖ := by
  let _ := D.top
  have a := (laws (g := 1) h (mem_ball_self (D.pos (D.c p z))) (by rw [one_smul,D.centre])).2.2.1
  obtain ⟨U,u,k⟩ := square_nhds (strict_lip a)
  refine ⟨_,add_nonneg (norm_nonneg (diff D p 1 (D.c p z) 0)) zero_le_one,?_⟩
  have t := (Chart.cont h).tendsto
  filter_upwards [t.eventually (back_center D (D.c p z)),
    (tendsto_back D (D.c p z) |>.comp t).eventually u,isOpen_ball.mem_nhds h] with y e q w
  have v := k _ q _ (mem_of_mem_nhds u)
  simpa only [Chart.change,Function.comp_apply,one_smul,e.2,back_c w,D.centre,back_c h,
    sub_zero] using v


open Module
variable {K W : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W} {N : X → Bld K W n}
open Finset
open scoped Classical
namespace Profile
variable (S : Profile D ρ N) {p : X} {z : D.E}
variable [FiniteDimensional K W] [CharZero K]
  (δ : ℝ) (F : (S.localFamily p).Values ℂ)

def realise : S.Values ℝ := fun x =>
  if h : D.c p (back D p x) = x then
    h ▸ (fun i => blend δ (F (back D p x) i) : S.ι (D.c p (back D p x)) → ℝ)
  else fun _ => 0

theorem realise_on (k : z ∈ ball 0 (D.r p)) :
    S.realise δ F (D.c p z) = fun i => blend δ (F z i) := by
  have := S.plain
  have a := back_c k
  have u : D.c p (back D p (D.c p z)) = D.c p z := congrArg _ a
  rw [realise,dite_eq_left u]
  generalize back D p (D.c p z) = y at u a ⊢
  subst y
  rfl

theorem realise_avg (x : D.E) (i : S.ι (D.c p x)) (k : z ∈ ball 0 (D.r p)) :
    S.mean (D.c p x) i (S.realise δ F) (D.c p z) =
      blend δ ((S.localFamily p).mean x i F z) := by
  rw [mean,realise_on S δ F k,FormFamily.mean,blend_avg]
  rfl

theorem blend_eq (k : z ∈ ball 0 (D.r p)) (i : S.ι (D.c p z)) :
    (blend δ).comp (((S.localFamily p).ξ z i).restrictScalars ℝ) =
      (S.beta δ (D.c p z) i).comp (atPoint D p z) := by
  have := S.plain
  have a := (laws (p := D.c p z) (g := 1) (mem_ball_self (D.pos _)) k
    (by rw [D.centre,one_smul])).2.2.2
  ext v
  change (hol (S.localForm p z i) v).re + δ * (hol (S.localForm p z i) v).im =
    bend δ (S.α _ i) (atPoint D p z v)
  rw [hol_re,hol_apply,bend_apply]
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,
    localForm,ContinuousLinearMap.comp_apply,atPoint,a,ContinuousLinearMap.coe_restrictScalars',
    map_smul,zero_sub,mul_neg]
  rfl

theorem realise_deriv (k : z ∈ ball 0 (D.r p)) (i : S.ι (D.c p z))
    (d : HasStrictFDerivAt ((S.localFamily p).mean z i F) ((S.localFamily p).ξ z i) z) :
    Deriv D (S.mean (D.c p z) i (S.realise δ F)) (S.beta δ (D.c p z) i) (D.c p z) := by
  have := S.plain
  apply Deriv.of_chart k
  rw [← S.blend_eq δ k i]
  apply ((blend δ).hasStrictFDerivAt.comp _ (d.restrictScalars ℝ)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds k] with y h using (S.realise_avg δ F _ i h).symm

end Profile

end Tilt
end SphereIntegrality
end
