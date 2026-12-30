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
public import LeanK6.SphereIntegrality.NormDeformations.Vary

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
open Matrix Metric Polar LeanK6.PeriodMaps Harmonic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X K : Type} [Group Γ] [MulAction Γ X]
    [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {D : Elliptic.ClosedHermitianForm Γ X} {A : Γ →* Sq n K} {θ : ℕ → ℝ}

structure Planes (D : Elliptic.ClosedHermitianForm Γ X) (A : Γ →* Sq n K) (θ : ℕ → ℝ) where
  P : ℕ → ℝ
  pos : ∀ i, 0 < P i
  F : ℕ → X → Polar n K
  N : ℕ → X → ℂ → Vec n K → ℝ
  rep : ∀ i x, (F i x).Represents (P i) (reachRadius n (P i) i) (N i x)
  common : ∀ i j x, N i x 0 = N j x 0
  act : ∀ i g x v, ‖v‖ ≤ reachRadius n (P i) i →
    ∀ u, N i (g • x) v (operator A g u) = N i x v u
  regular : ∀ x, ∃ r, 0 < r ∧ r ≤ D.r x ∧ ∃ C, 0 ≤ C ∧ ∀ i,
    ∀ z ∈ ball (0 : D.E) r,
    Labeled (F i ∘ D.c x) z (P i) ∧
    Variation (N i ∘ D.c x) z (P i) (reachRadius n (P i) i) C (θ i)

namespace Planes
variable (H : Planes D A θ)

def marks (i : ℕ) : Marks X K n :=
  ⟨H.P i,H.pos i,fun x => (H.F i x).p,fun x => basisMap (H.F i x).b,fun x => (H.F i x).u⟩

theorem acts (i : ℕ) (g : Γ) (x : X) :
    (H.marks i).Rate i (θ i) (g • x) x 0 (A.toHomUnits g) :=
  (H.rep i (g • x)).isometry (H.rep i x) (H.pos i) (by positivity)
    (A.toHomUnits g) (H.act i g x)

theorem rates (t : ∀ i, 0 < θ i) : Rates D A θ H.marks := by
  refine ⟨fun i => (t i).le,fun i j => Aligned.of_equal ?_,fun g x i => ⟨H.acts i g x,?_⟩,?_⟩
  · intro x
    exact ((H.rep i x).zero (reachRadius_pos n (H.pos i) (by positivity)).le).symm.trans
      ((H.common i j x).trans ((H.rep j x).zero (reachRadius_pos n (H.pos j) (by positivity)).le))
  · have h := H.acts i g⁻¹ (g • x)
    rwa [inv_smul_smul,map_inv] at h
  · intro x
    obtain ⟨r,hr,r',C,hc,e⟩ := H.regular x
    refine ⟨r,hr,r',C+1,by positivity,fun i z hz => ?_⟩
    obtain ⟨f,b⟩ := e i z hz
    have law := b.cost (H.pos i) (by positivity) hc (t i)
      (F := H.F i ∘ D.c x) (fun w => H.rep i (D.c x w)) f
    filter_upwards [law] with w hw
    exact ⟨hw.1,by rw [inv_one]; exact hw.2⟩

include H in
theorem tilts [Nonempty X] (t : ∀ i, 0 < θ i) (lim : Tendsto θ atTop (𝓝 0))
    (cov : Covered D) : HasTilts A ∅ := (H.rates t).tilts lim cov

end Planes

end Tilt
end SphereIntegrality
end
