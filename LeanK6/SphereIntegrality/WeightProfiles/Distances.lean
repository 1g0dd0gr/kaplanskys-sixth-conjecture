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
public import LeanK6.SphereIntegrality.NormDeformations.Distortion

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
open Module
variable {K W : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W} {N : X → Bld K W n}
open Finset
open scoped Classical
namespace Profile
variable {S : Profile D ρ N} {p x : X}

def gap (S : Profile D ρ N) (p : X) (i j : S.ι p) : ℝ := ‖S.α p i - S.α p j‖

omit [IsUltrametricDist K] in
theorem gap_symm (S : Profile D ρ N) (p : X) (i j : S.ι p) : S.gap p i j = S.gap p j i :=
  norm_sub_rev _ _

omit [IsUltrametricDist K] in
@[simp] theorem gap_self (S : Profile D ρ N) (p : X) (i : S.ι p) : S.gap p i i = 0 := by
  simp [gap]

omit [IsUltrametricDist K] in
theorem gap_pos (S : Profile D ρ N) (p : X) {i j : S.ι p} (e : i ≠ j) : 0 < S.gap p i j :=
  norm_pos_iff.mpr (sub_ne_zero.mpr ((S.inj _).ne e))

theorem gap_perm (S : Profile D ρ N) (g : Γ) (p : X) (i j : S.ι p) :
    S.gap (g • p) (S.perm g p i) (S.perm g p j) = S.gap p i j := by
  have := S.plain
  unfold gap
  rw [← S.perm_form g p i,← S.perm_form g p j,rotated,rotated,← ContinuousLinearMap.sub_comp,
    Chart.pull_iso]

theorem scale_gap (S : Profile D ρ N) (p : X) {δ : ℝ} (d : 0 < δ) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, ∀ i j,
      S.gap x i j < 4 * (S.gap p (S.branch p x i) (S.branch p x j) + δ) ∧
      S.gap p (S.branch p x i) (S.branch p x j) < S.gap x i j * 2 + δ := by
  have := S.plain
  let _ := D.top
  dsimp only
  rw [← Chart.center D p,eventually_map]
  filter_upwards [Chart.bounds D p,S.local_estimate p (half_pos d)] with z hz ez i j
  let a := S.α p (S.branch p (D.c p z) i)
  let b := S.α p (S.branch p (D.c p z) j)
  let c := S.localForm p z i
  let u := S.localForm p z j
  have e : ‖a-c‖ < δ/2 := ez.2 i
  have t : ‖b-u‖ < δ/2 := ez.2 j
  have r : ‖(a-b)-(c-u)‖ < δ := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have k : ‖c-u‖ ≤ S.gap (D.c p z) i j * 2 := by
    unfold c u localForm
    rw [← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hz.2.1 (norm_nonneg _))
  have q : S.gap (D.c p z) i j ≤ ‖c-u‖ * 4 := by
    unfold c u localForm
    rw [← ContinuousLinearMap.sub_comp]
    exact hz.2.2.1 _
  change _ < 4 * (‖a-b‖ + δ) ∧ ‖a-b‖ < _
  have y := (abs_norm_sub_norm_le _ _).trans_lt r
  constructor <;> linarith only [abs_lt.mp y,q,k]

theorem narrow (S : Profile D ρ N) (p : X) {d : ℝ} (h : 0 < d) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i j, S.branch p y i = S.branch p y j → S.gap y i j < d := by
  let _ := D.top
  filter_upwards [S.scale_gap p (show 0 < d/4 by positivity)] with y k i j e
  have r := (k i j).1
  rw [e,gap_self] at r
  linarith

def Separated (S : Profile D ρ N) (p : X) (σ : ℝ) := ∀ i j, i ≠ j → σ < S.gap p i j

omit [IsUltrametricDist K] in
theorem separated (S : Profile D ρ N) (p : X) : ∃ σ > 0, S.Separated p σ := by
  have h (i j : S.ι p) : ∀ᶠ σ in 𝓝 (0:ℝ), i ≠ j → σ < S.gap p i j := by
    by_cases e : i = j
    · exact .of_forall fun _ ne => (ne e).elim
    exact mem_of_superset (gt_mem_nhds (S.gap_pos p e)) fun _ k _ => k
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (a.and ((eventually_all.mpr fun i => eventually_all.mpr (h i)).filter_mono
    nhdsWithin_le_nhds)).exists

theorem Separated.apart {σ : ℝ} (h : S.Separated p σ) (e : 0 < σ) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i j, S.branch p y i ≠ S.branch p y j → σ/4 < S.gap y i j := by
  let _ := D.top
  filter_upwards [S.scale_gap p (half_pos e)] with y k i j ne
  linarith only [h _ _ ne,(k i j).2]

end Profile

end Tilt
end SphereIntegrality
end
