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
public import LeanK6.SphereIntegrality.NormDeformations.Prepared
public import LeanK6.SphereIntegrality.LocalDecompositions.Pullback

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}

namespace Chart
variable {p q : X} {y z : D.E} {g : Γ}

def back (D : ClosedHermitianForm Γ X) (p : X) : X → D.E := Function.invFunOn (D.c p) (ball 0 (D.r p))

theorem back_c [Subsingleton (D.chart p).G] (h : y ∈ ball 0 (D.r p)) : back D p (D.c p y) = y :=
  (D.inj p).leftInvOn_invFunOn h

@[simp] theorem back_self (D : ClosedHermitianForm Γ X) (p : X) : back D p p = 0 := by
  have m : (0 : D.E) ∈ ball 0 (D.r p) := mem_ball_self (D.pos _)
  obtain ⟨a,h⟩ := (D.chart p).orbit 0 m (back D p (D.c p 0))
    (Function.invFunOn_apply_mem m) (Function.invFunOn_apply_eq m).symm
  rwa [map_zero,D.centre] at h

theorem center (D : ClosedHermitianForm Γ X) (p : X) :
    let _ := D.top
    map (D.c p) (𝓝 0) = 𝓝 p := by
  simpa only [D.centre] using D.nhds_chart p (mem_ball_self (D.pos p))

theorem cont (h : y ∈ ball 0 (D.r p)) :
    let _ := D.top
    ContinuousAt (D.c p) y := by
  let _ := D.top
  exact (D.cont p).continuousAt (isOpen_ball.mem_nhds h)

theorem back_near (h : y ∈ ball 0 (D.r p)) :
    let _ := D.top
    ∀ᶠ x in 𝓝 (D.c p y), back D p x ∈ ball 0 (D.r p) ∧ D.c p (back D p x) = x := by
  let _ := D.top
  dsimp only
  rw [← D.nhds_chart p h,eventually_map]
  filter_upwards [isOpen_ball.mem_nhds h] with z hz
  exact ⟨Function.invFunOn_apply_mem hz,Function.invFunOn_apply_eq hz⟩

theorem back_center (D : ClosedHermitianForm Γ X) (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, back D p x ∈ ball 0 (D.r p) ∧ D.c p (back D p x) = x := by
  simpa only [D.centre] using back_near (D := D) (p := p) (mem_ball_self (D.pos _))

theorem back_lim [Subsingleton (D.chart p).G] (h : y ∈ ball 0 (D.r p)) :
    let _ := D.top
    Tendsto (back D p) (𝓝 (D.c p y)) (𝓝 y) := by
  let _ := D.top
  dsimp only
  rw [← D.nhds_chart p h,tendsto_map'_iff]
  apply tendsto_id.congr'
  filter_upwards [isOpen_ball.mem_nhds h] with t ht using (back_c ht).symm

theorem tendsto_back (D : ClosedHermitianForm Γ X) (p : X) :
    let _ := D.top
    Tendsto (back D p) (𝓝 p) (𝓝 0) := by
  let _ := D.top
  dsimp only
  rw [← center D p,tendsto_map'_iff,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ball_mem_nhds (0:D.E) (D.pos p),ball_mem_nhds (0:D.E) hε] with z m h
  have e : ‖back D p (D.c p z)‖ = ‖z‖ :=
    (D.chart p).norm (Function.invFunOn_apply_mem m) m (Function.invFunOn_apply_eq m)
  rw [dist_zero_right,Function.comp_apply,e]
  exact mem_ball_zero_iff.mp h

def change (D : ClosedHermitianForm Γ X) (p : X) (g : Γ) (q : X) (y : D.E) :=
  back D p (g • D.c q y)

theorem change_at [Subsingleton (D.chart p).G] (h : z ∈ ball 0 (D.r p)) (e : g • D.c q y = D.c p z) :
    change D p g q y = z := by rw [change,e,back_c h]

theorem change_smooth [Subsingleton (D.chart p).G] (h : z ∈ ball 0 (D.r p)) (k : y ∈ ball 0 (D.r q))
    (e : g • D.c q y = D.c p z) :
    ∀ᶠ w in 𝓝 y, ContDiffAt ℂ ∞ (change D p g q) w ∧
      change D p g q w ∈ ball 0 (D.r p) ∧ g • D.c q w = D.c p (change D p g q w) := by
  obtain ⟨φ,U,o,a,_,_,c,m,r,_⟩ := D.change p q g⁻¹ z h y k (by rw [← e,inv_smul_smul])
  have f (w) (hw : w ∈ U) : g • D.c q w = D.c p (φ w) := by rw [r _ hw,smul_inv_smul]
  have eq (w) (hw : w ∈ U) : change D p g q w = φ w := change_at (m hw) (f _ hw)
  filter_upwards [o.mem_nhds a] with w hw
  refine ⟨(c.contDiffAt (o.mem_nhds hw)).congr_of_eventuallyEq
    (mem_of_superset (o.mem_nhds hw) eq),?_⟩
  rw [eq _ hw]
  exact ⟨m hw,f w hw⟩

def diff (D : ClosedHermitianForm Γ X) (p : X) (g : Γ) (q : X) (y : D.E) :=
  fderiv ℝ (change D p g q) y

theorem laws [Subsingleton (D.chart p).G] (h : z ∈ ball 0 (D.r p)) (k : y ∈ ball 0 (D.r q))
    (e : g • D.c q y = D.c p z) : D.a p z = (fderiv ℂ (change D p g q) y).comp
      ((D.a q y).comp (ContinuousLinearMap.adjoint (fderiv ℂ (change D p g q) y))) ∧
    Function.Surjective (diff D p g q y) ∧
    HasStrictFDerivAt (change D p g q) (diff D p g q y) y ∧
    diff D p g q y = (fderiv ℂ (change D p g q) y).restrictScalars ℝ := by
  have a := change_smooth h k e
  obtain ⟨b,m,_⟩ := a.self_of_nhds
  have eq : ∀ᶠ w in 𝓝 y, D.c q w = g⁻¹ • D.c p (change D p g q w) :=
    a.mono fun _ r => by rw [← r.2.2,inv_smul_smul]
  have t := D.metric_law k b m eq
  rw [change_at h e] at t
  have v := b.restrict_scalars ℝ
  exact ⟨t,change_onto D k b m eq,v.hasStrictFDerivAt
    (v.differentiableAt (by simp)).hasFDerivAt (by simp),
    (fderiv_holo (b.of_le (by norm_num))).self_of_nhds⟩

def atPoint (D : ClosedHermitianForm Γ X) (p : X) (z : D.E) := diff D (D.c p z) 1 p z

theorem at_point [∀ u, Subsingleton (D.chart u).G] (h : z ∈ ball 0 (D.r p)) : Function.Surjective (atPoint D p z) ∧
    HasStrictFDerivAt (change D (D.c p z) 1 p) (atPoint D p z) z :=
  let a := laws (p := D.c p z) (g := 1) (mem_ball_self (D.pos _)) h (by rw [D.centre,one_smul])
  ⟨a.2.1,a.2.2.1⟩

theorem shift_zero (D : ClosedHermitianForm Γ X) (p : X) (z : D.E) :
    change D (D.c p z) 1 p z = 0 := by simp [change]

theorem at_0 (D : ClosedHermitianForm Γ X) (p : X) [Subsingleton (D.chart p).G] :
    atPoint D p 0 = ContinuousLinearMap.id ℝ _ := by
  have e : change D p 1 p =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds _ (D.pos p)] with z hz
    rw [change,one_smul,back_c hz,id_eq]
  rw [atPoint,D.centre,diff,e.fderiv_eq,fderiv_id]

end Chart

end Tilt
end SphereIntegrality
end
