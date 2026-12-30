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

public import LeanK6.Rigidity.HarmonicForms.Stokes

@[expose] public section

set_option autoImplicit false

/-! §4.1. Equivariant functions on a Kähler manifold, read in the normal
charts, and the Laplace operator at every point of a normal chart. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth functions, read in the normal charts. -/
def Smooth (u : X → V) : Prop := ∀ p, ContDiffOn ℝ ∞ (fun x => u (K.c p x)) (ball 0 (K.r p))

variable {K}

theorem Smooth.at {u : X → V} (hu : K.Smooth u) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) : ContDiffAt ℝ ∞ (fun x => u (K.c p x)) x :=
  (hu p).contDiffAt (isOpen_ball.mem_nhds hx)

theorem Smooth.map {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {u : X → V}
    (hu : K.Smooth u) (T : V →L[ℝ] V') : K.Smooth fun p => T (u p) := fun p =>
  T.contDiff.comp_contDiffOn (hu p)

theorem Smooth.translate {u : X → V} (hu : K.Smooth u) (g : Γ) : K.Smooth fun p => u (g • p) := by
  intro q y hy
  have h0 : (0 : K.E) ∈ ball 0 (K.r (g • K.c q y)) := mem_ball_self (K.pos _)
  obtain ⟨φ,N,oN,yN,-,φy,sφ,mφ,eq,-⟩ := K.change (g • K.c q y) q g⁻¹ 0 h0 y hy (by
    rw [K.centre,inv_smul_smul])
  have h₁ : ContDiffAt ℝ ∞ φ y := (sφ.contDiffAt (oN.mem_nhds yN)).restrict_scalars ℝ
  have h₂ := (hu.at (g • K.c q y) (x := φ y) (by rw [φy]; exact h0)).comp y h₁
  refine (h₂.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [oN.mem_nhds yN] with z hz
  rw [eq z hz,smul_inv_smul]; rfl

variable (s : K.Scale)

/-- Functions which are smooth in the charts of the net are smooth in the normal charts. -/
theorem Scale.smooth_of {u : X → V} (hu : s.net.Smooth u) : K.Smooth u := by
  intro q y hy
  obtain ⟨g,i,x,hx,e⟩ := s.net.cover (K.c q y)
  have hx4 : x ∈ ball (0 : K.E) 4 := ball_subset_ball (by norm_num) hx
  have hδ := s.pos (s.centre i)
  obtain ⟨φ,N,oN,yN,-,φy,sφ,mφ,eq,-⟩ := K.change (s.centre i) q g _ (s.maps _ hx4) y hy e.symm
  have h₁ : ContDiffAt ℝ ∞ (fun z => (s.δ (s.centre i))⁻¹ • φ z) y :=
    ((sφ.contDiffAt (oN.mem_nhds yN)).restrict_scalars ℝ).const_smul _
  have v : (s.δ (s.centre i))⁻¹ • φ y = x := by rw [φy]; exact inv_smul_smul₀ hδ.ne' x
  have h₂ : ContDiffAt ℝ ∞ (fun x => u (g • s.net.c i x)) ((s.δ (s.centre i))⁻¹ • φ y) := by
    rw [v]; exact (hu g i).contDiffAt (isOpen_ball.mem_nhds hx4)
  refine ((h₂.comp y h₁).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [oN.mem_nhds yN] with z hz
  rw [eq z hz]
  change _ = u (g • K.c (s.centre i) (s.δ (s.centre i) • (s.δ (s.centre i))⁻¹ • φ z))
  rw [smul_inv_smul₀ hδ.ne']

theorem Scale.to_net {u : X → V} (hu : K.Smooth u) : s.net.Smooth u := fun g i =>
  ((hu.translate g) (s.centre i)).comp (contDiff_const_smul (s.δ (s.centre i))).contDiffOn
    (s.maps _)

/-- The sections of the net, read in the normal charts. -/
theorem Scale.mem_sect {ρ : Γ →* (V →L[ℝ] V)} {u : X → V} :
    u ∈ s.net.sect ρ ↔ K.Smooth u ∧ ∀ g p, u (g • p) = ρ g (u p) := by
  constructor
  · intro h
    exact ⟨s.smooth_of (Net.sect_smooth h),h.2⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun i => ?_,h₂⟩
    have := s.to_net h₁ 1 i
    simpa only [one_smul] using this

/-- The Laplace operator in a normal chart. -/
theorem Scale.lap_normal {u : X → V} (hu : K.Smooth u) (q : X) {y : K.E}
    (hy : y ∈ ball (0 : K.E) (K.r q)) :
    s.net.lap u (K.c q y) = lapl (fun x => re (K.a q x)) (fun x => u (K.c q x)) y := by
  obtain ⟨g,i,x,hx,e⟩ := s.net.cover (K.c q y)
  have hx4 : x ∈ ball (0 : K.E) 4 := ball_subset_ball (by norm_num) hx
  have hδ := s.pos (s.centre i)
  obtain ⟨φ,N,oN,yN,-,φy,sφ,mφ,eq,law⟩ := K.change (s.centre i) q g _ (s.maps _ hx4) y hy e.symm
  let ψ : K.E → K.E := fun z => (s.δ (s.centre i))⁻¹ • φ z
  have sφ' : ContDiffAt ℂ ∞ φ y := sφ.contDiffAt (oN.mem_nhds yN)
  have sψ : ContDiffAt ℂ ∞ ψ y := (scaling (s.δ (s.centre i))⁻¹).contDiffAt.comp y sφ'
  have v : ψ y = x := by
    change (s.δ (s.centre i))⁻¹ • φ y = x
    rw [φy]; exact inv_smul_smul₀ hδ.ne' x
  have hu' := s.to_net hu g i
  have h₂ : ContDiffAt ℝ ∞ (fun x => u (g • s.net.c i x)) (ψ y) := by
    rw [v]; exact hu'.contDiffAt (isOpen_ball.mem_nhds hx4)
  have d : fderiv ℂ ψ y = ((s.δ (s.centre i) : ℂ)⁻¹) • fderiv ℂ φ y := by
    have : ψ = fun z => ((s.δ (s.centre i) : ℂ)⁻¹) • φ z := funext fun z => by
      rw [← Complex.ofReal_inv]; exact (Complex.coe_smul _ _).symm
    rw [this]
    exact fderiv_const_smul (sφ'.differentiableAt (by simp)) _
  have t := trace_change (sψ.of_le (by norm_num)) (b := K.a q y) (K.symm q y hy) (fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [inner_zero_right]; exact le_rfl
    · exact (K.posdef q y hy v hv).le) rfl (h₂.of_le (by norm_num))
  have near : (fun x => u (K.c q x)) =ᶠ[𝓝 y] (fun x => u (g • s.net.c i x)) ∘ ψ := by
    filter_upwards [oN.mem_nhds yN] with z hz
    rw [eq z hz]
    change _ = u (g • K.c (s.centre i) (s.δ (s.centre i) • (s.δ (s.centre i))⁻¹ • φ z))
    rw [smul_inv_smul₀ hδ.ne']
  rw [lapl,hess_congr near,t,← e,Net.lap_at (s.to_net hu) g i hx4,v,lapl,
    ← tr₂_smul]
  congr 1
  have l := law y yN
  rw [φy] at l
  ext w
  change (s.δ (s.centre i) ^ 2)⁻¹ • (K.a (s.centre i) (s.δ (s.centre i) • x)) w =
    (fderiv ℂ ψ y) (K.a q y (ContinuousLinearMap.adjoint (fderiv ℂ ψ y) w))
  have c : (starRingEnd ℂ) ((s.δ (s.centre i) : ℂ)⁻¹) = (s.δ (s.centre i) : ℂ)⁻¹ := by
    rw [map_inv₀,Complex.conj_ofReal]
  rw [d,map_smulₛₗ,c,l]
  change _ = ((s.δ (s.centre i) : ℂ)⁻¹) • fderiv ℂ φ y (K.a q y
    (((s.δ (s.centre i) : ℂ)⁻¹) • ContinuousLinearMap.adjoint (fderiv ℂ φ y) w))
  rw [map_smul,map_smul,smul_smul,← Complex.coe_smul]
  change _ • fderiv ℂ φ y (K.a q y (ContinuousLinearMap.adjoint (fderiv ℂ φ y) w)) = _
  congr 1
  push_cast
  rw [pow_two,mul_inv]

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
