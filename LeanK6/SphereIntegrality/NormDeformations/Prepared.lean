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
public import LeanK6.SphereIntegrality.NormDeformations.Planes
public import LeanK6.SphereIntegrality.NormDeformations.Sections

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
open Matrix Metric Polar LeanK6.PeriodMaps Harmonic HarmonicMaps
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X K : Type} [Group Γ] [MulAction Γ X]
    [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {D : Elliptic.ClosedHermitianForm Γ X} {A : Γ →* Sq n K} {θ : ℕ → ℝ}
    {N : X → Bld K (Vec n K) n}

theorem locallyCompact (D : Elliptic.ClosedHermitianForm Γ X) :
    let _ := D.top
    LocallyCompactSpace X := by
  let _ := D.top
  let _ := D.t2
  have : WeaklyLocallyCompactSpace X := by
    constructor
    intro x
    have p := half_pos (D.pos x)
    have s : closedBall (0:D.E) (D.r x/2) ⊆ ball 0 (D.r x) :=
      closedBall_subset_ball (half_lt_self (D.pos x))
    refine ⟨_,(isCompact_closedBall _ _).image_of_continuousOn ((D.cont x).mono s),?_⟩
    have q := D.nhds_chart x (mem_ball_self (D.pos x))
    rw [D.centre] at q
    rw [← q]
    exact image_mem_map (closedBall_mem_nhds _ p)
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

theorem exists_solution [Nonempty X] (D : Elliptic.ClosedHermitianForm Γ X)
    {M : X → Model X K (Vec n K) n} {R : ℝ} (p : 0 < R) :
    let _ := D.top
    Models (operator A) N M R → Nonempty (Solution (operator A) N M R) := by
  let _ := D.top
  let _ := D.t2
  let _ := locallyCompact D
  let _ : ContinuousConstSMul Γ X := ⟨D.smul_cont⟩
  obtain ⟨S,k,e⟩ := D.compact
  dsimp only
  intro m
  exact m.solve D.proper ⟨S,k,Set.subset_univ _,fun x _ => e x⟩ p

structure Prepared (D : Elliptic.ClosedHermitianForm Γ X) (A : Γ →* Sq n K)
    (N : X → Bld K (Vec n K) n) (θ : ℕ → ℝ) where
  P : ℕ → ℝ
  pos : ∀ i, 0 < P i
  M : ℕ → X → Model X K (Vec n K) n
  models : let _ := D.top
           ∀ i, Models (operator A) N (M i) (wideRadius n (reachRadius n (P i) i))
  card : ∀ i x, Fintype.card (M i x).ι ≤ n
  control : ∀ x, ∃ r, 0 < r ∧ r ≤ D.r x ∧ ∃ C, 0 ≤ C ∧ ∀ i,
    ∀ z ∈ ball (0 : D.E) r, let L := (M i (D.c x z)).pull (D.c x)
    L.Lifted z (P i) ∧ L.Tuned z (P i) (reachRadius n (P i) i) C (θ i)

namespace Prepared
variable (H : Prepared D A N θ)

theorem labels (i : ℕ) (x : X) : ∀ j, ∃ r, (H.M i x).w j x = phase (H.P i) r := by
  obtain ⟨r,p,_,_,_,b⟩ := H.control x
  have h := (b i 0 (mem_ball_self p)).1
  rw [D.centre] at h
  obtain ⟨f,_,e⟩ := h
  intro j
  have v : (H.M i x).w j (D.c x 0) = phase (H.P i) (f j 0) := e.self_of_nhds j
  rw [D.centre] at v
  exact ⟨_,v⟩

include H in
theorem planes [Nonempty X] (t : ∀ i, 0 < θ i) : Nonempty (Planes D A θ) := by
  let _ := D.top
  let R i := reachRadius n (H.P i) (i:ℕ)
  have rp (i : ℕ) : 0 < R i := reachRadius_pos _ (H.pos i) (by positivity)
  let U (i : ℕ) : Solution (operator A) N (H.M i) (wideRadius n (R i)) :=
    Classical.choice (exists_solution D ((rp i).trans (wide_large n (rp i).le)) (H.models i))
  choose Q q using fun i x => (U i).polar (H.models i) x (rp i).le (H.card i x) (H.labels i x)
  refine ⟨H.P,H.pos,Q,fun i x v => ((U i).F (x,v)).val,q,?_,?_,?_⟩
  · intro i j x
    rw [(U i).start,(U j).start]
  · exact fun i g x v hv => (U i).act g x v (hv.trans_lt (wide_large n (rp i).le))
  intro x
  obtain ⟨r,p,a,C,hc,b⟩ := H.control x
  refine ⟨r,p,a,C+1,by positivity,fun i z hz => ?_⟩
  have c : ∀ᶠ y in 𝓝 z, ContinuousAt (D.c x) y := by
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball a hz)] with y hy
    exact (D.cont x).continuousAt (isOpen_ball.mem_nhds hy)
  exact (U i).variation (H.models i) (q i) (H.pos i) (rp i) (t i)
    (focus_inside n (H.pos i) (by positivity)) c (b i z hz).1 (b i z hz).2

include H in
theorem tilts [Nonempty X] (t : ∀ i, 0 < θ i) (lim : Tendsto θ atTop (𝓝 0))
    (cov : Covered D) : HasTilts A ∅ := by
  obtain ⟨a⟩ := H.planes t
  exact a.tilts t lim cov

end Prepared

end Tilt
end SphereIntegrality
end
