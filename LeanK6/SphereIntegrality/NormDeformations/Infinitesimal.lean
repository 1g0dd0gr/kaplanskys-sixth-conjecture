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
public import LeanK6.SphereIntegrality.NormDeformations.Exact
public import LeanK6.SphereIntegrality.NormDeformations.Metric

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Metric LeanK6.PeriodMaps.Harmonic HarmonicMaps
attribute [local instance] InnerProductSpace.complexToReal

namespace Tilt
variable {Γ X K : Type} [Group Γ] [MulAction Γ X]
    [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {p : X → Fin n → ℝ} {B : X → IsoMat n K} {θ : ℕ → ℝ}
    {D₀ : Elliptic.ClosedHermitianForm Γ X} {A : Γ →* Sq n K}

structure Infinitesimal (D₀ : Elliptic.ClosedHermitianForm Γ X) (A : Γ →* Sq n K)
    (p : X → Fin n → ℝ) (B : X → IsoMat n K) (θ : ℕ → ℝ)
    (L : Germ.Motion Γ X (IsoMat n (Series K)) := Germ.stationary (act A)) where
  F : ℕ → X → X → IsoMat n (Series K)
  self : ∀ i x, F i x x = 1
  law : let _ := D₀.top
        ∀ i x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
          Error p B x z (-↑i) (F i x y * F i y z) (F i x z)
  equiv : let _ := D₀.top
          ∀ g i x, ∀ᶠ y in 𝓝 x, Error p B (g • x) (g • y) (-↑i) (F i (g • x) (g • y))
            (L.val g x i * F i x y * (L.val g y i)⁻¹)
  short : ∀ x, ∃ r : ℝ, 0 < r ∧ r ≤ D₀.r x ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    ∀ z ∈ ball (0 : D₀.E) r, ∀ᶠ w in 𝓝 z,
      Reach p B (θ i) (D₀.c x z) (D₀.c x w) (C * dist w z) (F i (D₀.c x z) (D₀.c x w))

namespace Infinitesimal
variable {L : Germ.Motion Γ X (IsoMat n (Series K))}

omit [IsUltrametricDist K] in
theorem small (H : Infinitesimal D₀ A p B θ L) (t : ∀ i, 0 ≤ θ i) (i : ℕ) (x : X) :
    let _ := D₀.top
    ∀ᶠ y in 𝓝 x, Reach p B (θ i) x y 1 (H.F i x y) := by
  let _ := D₀.top
  obtain ⟨r,hr,s,C,_,e⟩ := H.short x
  have near := e i 0 (mem_ball_self hr)
  rw [D₀.centre] at near
  have con : Continuous (fun w : D₀.E => C * dist w 0) := by fun_prop
  have lt : ∀ᶠ w : D₀.E in 𝓝 0, C * dist w 0 < 1 :=
    (con.tendsto 0).eventually (gt_mem_nhds (by simp))
  obtain ⟨V,hv,o,m⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0:D₀.E) (D₀.pos x)) (near.and lt))
  have openV := D₀.image x V (fun _ h => (hv h).1) o
  filter_upwards [openV.mem_nhds ⟨0,m,D₀.centre x⟩] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  exact (hv hw).2.1.mono (t i) (hv hw).2.2.le

theorem transport [∀ p, Subsingleton (D₀.chart p).G] (H : Infinitesimal D₀ A p B θ) (t : ∀ i, 0 ≤ θ i) (iso : Isometric p B A) :
    let _ := D₀.top
    Nonempty (Transport A θ p B) := by
  let _ := D₀.top
  let _ : ContinuousConstSMul Γ X := ⟨D₀.smul_cont⟩
  let F (i : ℕ) : Germ (meters p B t i) (-↑i) := ⟨H.F i,H.self i,H.small t i,H.law i⟩
  have sym (g : Γ) (i : ℕ) : (F i).Symmetry (g • ·) (fun _ => act A g) :=
    iso.symmetry g (H.equiv g i)
  choose r hr s data using H.short
  choose C hc e using data
  obtain ⟨q⟩ := Germ.approximate (A := Germ.stationary (act A)) D₀ hr s F (fun x => ⟨C x,hc x,e x⟩) sym
  exact exact_transport q

end Infinitesimal

variable [ProperSpace K] [MeasurableSpace D₀.E] [BorelSpace D₀.E]
    (U : EMap D₀ n (operator A))

def LocalGerms : Prop :=
  ∃ (b : X → Frame n K) (p : X → Fin n → ℝ) (θ : ℕ → ℝ),
    (∀ x, (U.u x).val = wnorm (b x) (p x)) ∧ (∀ i, 0 ≤ θ i) ∧ Tendsto θ atTop (𝓝 0) ∧
    Nonempty (Infinitesimal D₀ A p (fun x => basisMap (b x)) θ)

theorem local_steps [∀ p, Subsingleton (D₀.chart p).G] (h : LocalGerms U) : LocalSteps U := by
  obtain ⟨b,p,θ,norm,t,lim,⟨H⟩⟩ := h
  exact ⟨b,p,θ,norm,lim,H.transport t (frame_bound U b p norm)⟩

theorem tilts_of_germs [Nonempty X] (cov : Covered D₀) (h : LocalGerms U) : HasTilts A ∅ := by
  have := cov.1
  exact hasTilts_of_steps U cov (local_steps U h)

end Tilt

def HarmonicGerms : Prop :=
  ∀ {G X : Type} [Group G] [MulAction G X] [Group.FG G] [Nonempty X]
    (D : Elliptic.ClosedHermitianForm G X) [MeasurableSpace D.E] [BorelSpace D.E], Covered D →
    ∀ {n : ℕ} [NeZero n] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
      [ProperSpace K] [CharZero K] (A : G →* Sq n K) (U : EMap D n (operator A)), Tilt.LocalGerms U

theorem harmonic_of_germs (input : HarmonicGerms) : HarmonicTilts := by
  intro G X _ _ _ _ D _ _ cov n _ K _ _ _ _ A U
  exact Tilt.tilts_of_germs U cov (input D cov K A U)

theorem divisibility_of_germs (input : HarmonicGerms)
    {k H V : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V] [IsSimpleModule H V] :
    Module.finrank k V ∣ Module.finrank k H :=
  divisibility_of_harmonic (harmonic_of_germs input)

end SphereIntegrality
end
