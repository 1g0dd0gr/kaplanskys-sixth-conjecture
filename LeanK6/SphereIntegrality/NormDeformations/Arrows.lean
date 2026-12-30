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
public import LeanK6.SphereIntegrality.NormDeformations.Moving
public import LeanK6.SphereIntegrality.NormDeformations.Infinitesimal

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

theorem Infinitesimal.tilts [Nonempty X] {L : Germ.Motion Γ X (IsoMat n (Series K))}
    (H : Infinitesimal D₀ A p B θ L) (m : Lifted θ p B A L)
    (t : ∀ i, 0 ≤ θ i) (lim : Tendsto θ atTop (𝓝 0)) (cov : Covered D₀) : HasTilts A ∅ := by
  let _ := D₀.top
  let _ := D₀.conn
  let _ : ContinuousConstSMul Γ X := ⟨D₀.smul_cont⟩
  let F (i : ℕ) : Germ (meters p B t i) (-↑i) := ⟨H.F i,H.self i,H.small t i,H.law i⟩
  have sym (g : Γ) (i : ℕ) : (F i).Symmetry (g • ·) (fun x => L.val g x i) :=
    m.symmetry g i (H.equiv g i)
  choose r hr s data using H.short
  choose C hc e using data
  have := cov.1
  obtain ⟨q⟩ := Germ.approximate (A := L) D₀ hr s F (fun x => ⟨C x,hc x,e x⟩) sym
  obtain ⟨S,N,_,_,_,_,_,π,hπ⟩ := cov.2
  exact m.tilts hπ (Classical.arbitrary X) q lim

end Tilt
end SphereIntegrality
end
