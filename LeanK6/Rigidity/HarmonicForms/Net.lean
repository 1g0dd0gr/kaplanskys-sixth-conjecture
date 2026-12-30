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

public import LeanK6.Rigidity.HarmonicForms.OrbitGerms

@[expose] public section

set_option autoImplicit false

/-! §4.1. A cocompact proper action on a manifold, read in finitely many
charts, with an invariant second order operator without first order
terms, and the smooth equivariant functions with values in a
representation. For a Kähler manifold the operator is the Laplace
operator, and the charts are holomorphic. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

theorem hess_congr {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : W → V} {x : W} (h : u =ᶠ[𝓝 x] v) :
    hess u x = hess v x := (h.fderiv (𝕜 := ℝ)).fderiv_eq

/-- Finitely many charts for a proper cocompact action, with the
coefficients of an invariant operator. -/
structure Net (Γ X W : Type) [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] where
  ι : Type
  [fin : Fintype ι]
  c : ι → W → X
  a : ι → W → W →L[ℝ] W
  κ : ι → ℝ
  Λ : ℝ
  pos : ∀ i, 0 < κ i
  smooth : ∀ i, ContDiffOn ℝ ∞ (a i) (ball 0 4)
  mild : ∀ i, Mild (a i) (closedBall 0 3) Λ
  cover : ∀ p, ∃ (g : Γ) (i : ι), ∃ x ∈ ball (0 : W) 1, g • c i x = p
  chart : ∀ i, Rotations ℝ (c i) 4
  finite : ∀ i j, {g : Γ | ∃ x ∈ ball (0 : W) 4, ∃ y ∈ ball (0 : W) 4, c j y = g • c i x}.Finite
  closed : ∀ i j (g : Γ), ∀ y ∈ ball (0 : W) 4,
    (∀ x ∈ closedBall (0 : W) 3, c j y ≠ g • c i x) →
      ∀ᶠ z in 𝓝 y, ∀ x ∈ closedBall (0 : W) 3, c j z ≠ g • c i x
  change : ∀ i j (g : Γ), ∀ x ∈ ball (0 : W) 4, ∀ y ∈ ball (0 : W) 4, c j y = g • c i x →
    ∃ (φ : W → W) (N : Set W), IsOpen N ∧ y ∈ N ∧ N ⊆ ball 0 4 ∧ φ y = x ∧
      ContDiffOn ℝ ∞ φ N ∧ MapsTo φ N (ball 0 4) ∧ (∀ z ∈ N, c j z = g • c i (φ z)) ∧
      ∀ z ∈ N, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (v : W → V),
        ContDiffAt ℝ 2 v (φ z) → κ j • lapl (a j) (v ∘ φ) z = κ i • lapl (a i) v (φ z)

attribute [instance] Net.fin

namespace Net
variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (N : Net Γ X W)
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Smooth functions, not necessarily equivariant. -/
def Smooth (u : X → V) : Prop :=
  ∀ (g : Γ) i, ContDiffOn ℝ ∞ (fun x => u (g • N.c i x)) (ball 0 4)

/-- The operator, computed in a chosen chart. -/
def lap (u : X → V) (p : X) : V :=
  N.κ (N.cover p).choose_spec.choose • lapl (N.a (N.cover p).choose_spec.choose)
    (fun z => u ((N.cover p).choose • N.c (N.cover p).choose_spec.choose z))
      (N.cover p).choose_spec.choose_spec.choose

variable {N}

/-- Equality of smooth functions near a point of a chart. -/
theorem lapl_eq {a : W → W →L[ℝ] W} {u v : W → V} {x : W} (h : u =ᶠ[𝓝 x] v) :
    lapl a u x = lapl a v x := by rw [lapl,lapl,hess_congr h]

/-- The operator in any chart. -/
theorem lap_at {u : X → V} (hu : N.Smooth u) (g : Γ) (i : N.ι) {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.lap u (g • N.c i x) = N.κ i • lapl (N.a i) (fun z => u (g • N.c i z)) x := by
  set p := g • N.c i x with hp
  obtain ⟨my,ey⟩ := (N.cover p).choose_spec.choose_spec.choose_spec
  rw [lap]
  set g' := (N.cover p).choose
  set j := (N.cover p).choose_spec.choose
  set y := (N.cover p).choose_spec.choose_spec.choose
  have e : N.c j y = (g'⁻¹*g) • N.c i x := by rw [mul_smul,← hp,← ey,inv_smul_smul]
  obtain ⟨φ,M,oM,yM,-,φy,-,-,eq,law⟩ := N.change i j _ x hx y
    (ball_subset_ball (by norm_num) my) e
  have l := law y yM V (fun z => u (g • N.c i z)) (by
    rw [φy]; exact smooth_at isOpen_ball (hu g i) hx 2)
  rw [φy] at l
  rw [← l]
  refine congrArg (N.κ j • ·) (lapl_eq ?_)
  filter_upwards [oM.mem_nhds yM] with z hz
  change u (g' • N.c j z) = u (g • N.c i (φ z))
  rw [eq z hz,← mul_smul,mul_inv_cancel_left]

variable (N)

/-- The smooth equivariant functions with values in a representation. -/
def sect (ρ : Γ →* (V →L[ℝ] V)) : Submodule ℝ (X → V) where
  carrier := {u | (∀ i, ContDiffOn ℝ ∞ (fun x => u (N.c i x)) (ball 0 4)) ∧
    ∀ g p, u (g • p) = ρ g (u p)}
  add_mem' {u v} hu hv := ⟨fun i => (hu.1 i).add (hv.1 i),fun g p => by
    change u _+v _ = _
    rw [hu.2,hv.2]; exact (map_add _ _ _).symm⟩
  zero_mem' := ⟨fun i => contDiffOn_const,fun g p => (map_zero _).symm⟩
  smul_mem' r u hu := ⟨fun i => (hu.1 i).const_smul r,fun g p => by
    change r • u _ = _
    rw [hu.2]; exact (map_smul _ _ _).symm⟩

variable {N} {ρ : Γ →* (V →L[ℝ] V)} {ρ' : Γ →* (V' →L[ℝ] V')}

theorem sect_smooth {u : X → V} (hu : u ∈ N.sect ρ) : N.Smooth u := fun g i => by
  have : (fun x => u (g • N.c i x)) = fun x => ρ g (u (N.c i x)) := funext fun x => hu.2 g _
  rw [this]; exact (ρ g).contDiff.comp_contDiffOn (hu.1 i)

theorem lapl_map (T : V →L[ℝ] V') {a : W → W →L[ℝ] W} {u : W → V} {x : W}
    (hu : ContDiffAt ℝ 2 u x) : lapl a (fun z => T (u z)) x = T (lapl a u x) := by
  have e : hess (fun z => T (u z)) x = (ContinuousLinearMap.compL ℝ W V V' T).comp (hess u x) := by
    have h₁ : fderiv ℝ (fun z => T (u z)) =ᶠ[𝓝 x] fun z => T.comp (fderiv ℝ u z) := by
      filter_upwards [hu.eventually two_finite] with z hz
      exact (T.hasFDerivAt.comp z (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
    have d : HasFDerivAt (fderiv ℝ u) (hess u x) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    exact h₁.fderiv_eq.trans
      (((ContinuousLinearMap.compL ℝ W V V' T).hasFDerivAt.comp x d).fderiv)
  rw [lapl,lapl,e,tr₂,tr₂,map_sum]; rfl

/-- The operator commutes with linear maps. -/
theorem lap_map (T : V →L[ℝ] V') {u : X → V} (hu : N.Smooth u) :
    N.lap (fun p => T (u p)) = fun p => T (N.lap u p) := by
  funext p
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  have hT : N.Smooth (fun p => T (u p)) := fun g i => T.contDiff.comp_contDiffOn (hu g i)
  rw [lap_at hT g i hx',lap_at hu g i hx',map_smul,
    lapl_map T (smooth_at isOpen_ball (hu g i) hx' 2)]

theorem Smooth.translate {u : X → V} (hu : N.Smooth u) (g : Γ) : N.Smooth (fun p => u (g • p)) :=
  fun h i => by
    have := hu (g*h) i
    simpa only [mul_smul] using this

theorem lap_translate {u : X → V} (hu : N.Smooth u) (g : Γ) (p : X) :
    N.lap (fun p => u (g • p)) p = N.lap u (g • p) := by
  obtain ⟨h,i,x,hx,rfl⟩ := N.cover p
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  rw [lap_at (hu.translate g) h i hx',← mul_smul,lap_at hu (g*h) i hx']
  simp only [mul_smul]

theorem lap_sect {u : X → V} (hu : u ∈ N.sect ρ) : N.lap u ∈ N.sect ρ := by
  have hs := sect_smooth hu
  refine ⟨fun i => ?_,fun g p => ?_⟩
  · have h₁ : ContDiffOn ℝ ∞ (fun x => N.κ i • lapl (N.a i) (fun z => u (N.c i z)) x) (ball 0 4) :=
      (smooth_lapl isOpen_ball (N.smooth i) (hu.1 i)).const_smul _
    refine h₁.congr fun x hx => ?_
    have := lap_at hs (1 : Γ) i hx
    simpa only [one_smul] using this
  · rw [← lap_translate hs g p]
    refine Eq.trans ?_ (congrFun (lap_map (ρ g) hs) p)
    exact congrArg (fun v => N.lap v p) (funext fun p => hu.2 g p)

/-- The operator in a chart, for equivariant functions. -/
theorem lap_chart {u : X → V} (hu : u ∈ N.sect ρ) (i : N.ι) {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.lap u (N.c i x) = N.κ i • lapl (N.a i) (fun z => u (N.c i z)) x := by
  have := lap_at (sect_smooth hu) (1 : Γ) i hx
  simpa only [one_smul] using this

theorem lapl_add {a : W → W →L[ℝ] W} {u v : W → V} {x : W} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) : lapl a (fun z => u z+v z) x = lapl a u x+lapl a v x := by
  have e : hess (fun z => u z+v z) x = hess u x+hess v x := by
    have h₁ : fderiv ℝ (fun z => u z+v z) =ᶠ[𝓝 x] fun z => fderiv ℝ u z+fderiv ℝ v z := by
      filter_upwards [hu.eventually two_finite,hv.eventually two_finite] with z h₁ h₂
      exact fderiv_fun_add (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
    have d : ∀ {f : W → V}, ContDiffAt ℝ 2 f x → DifferentiableAt ℝ (fderiv ℝ f) x := fun hf =>
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact h₁.fderiv_eq.trans (fderiv_fun_add (d hu) (d hv))
  rw [lapl,lapl,lapl,e,tr₂,tr₂,tr₂,← Finset.sum_add_distrib]; rfl

theorem lap_add {u v : X → V} (hu : N.Smooth u) (hv : N.Smooth v) :
    N.lap (fun p => u p+v p) = fun p => N.lap u p+N.lap v p := by
  funext p
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  have hs : N.Smooth (fun p => u p+v p) := fun g i => (hu g i).add (hv g i)
  rw [lap_at hs g i hx',lap_at hu g i hx',lap_at hv g i hx',← smul_add,
    lapl_add (smooth_at isOpen_ball (hu g i) hx' 2) (smooth_at isOpen_ball (hv g i) hx' 2)]

variable (N ρ) in
/-- The operator on equivariant functions. -/
def Lap : N.sect ρ →ₗ[ℝ] N.sect ρ where
  toFun u := ⟨N.lap u.1,lap_sect u.2⟩
  map_add' u v := Subtype.ext (lap_add (sect_smooth u.2) (sect_smooth v.2))
  map_smul' r u := Subtype.ext
    (lap_map (r • ContinuousLinearMap.id ℝ V) (sect_smooth u.2))

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
