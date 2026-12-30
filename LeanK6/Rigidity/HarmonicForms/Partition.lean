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

public import LeanK6.Rigidity.HarmonicForms.Average

@[expose] public section

set_option autoImplicit false

/-! §4.1. An invariant partition of unity subordinate to the charts. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open Topology Filter Module Metric Set
open scoped ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (N : Net Γ X W)

variable (W) in
/-- A bump function which is one on the unit ball. -/
def bump₁ : ContDiffBump (0 : W) := ⟨1,2,one_pos,by norm_num⟩

variable (W) in
/-- A bump function which is one on the ball of radius two. -/
def bump₂ : ContDiffBump (0 : W) := ⟨2,3,two_pos,by norm_num⟩

theorem bump₁_off {x : W} (hx : x ∉ closedBall (0 : W) 2) : bump₁ W x = 0 := by
  refine (bump₁ W).zero_of_le_dist ?_
  rw [mem_closedBall,not_le] at hx; exact hx.le

theorem bump₂_off {x : W} (hx : x ∉ closedBall (0 : W) 3) : bump₂ W x = 0 := by
  refine (bump₂ W).zero_of_le_dist ?_
  rw [mem_closedBall,not_le] at hx; exact hx.le

theorem bump₁_bump : Bump (bump₁ W : W → ℝ) :=
  ⟨(bump₁ W).contDiff,fun _ hx => bump₁_off fun h =>
    hx (closedBall_subset_closedBall (by norm_num) h)⟩

theorem ext_nonneg {i : N.ι} {h : W → ℝ} (h0 : ∀ x, 0 ≤ h x) (p : X) : 0 ≤ N.ext i h p := by
  rw [ext,Rotations.push]; split_ifs with e
  · exact (N.chart i).total_nonneg h0 _
  · exact le_rfl

theorem one_le_local (i : N.ι) {x : W} (hx : x ∈ ball (0 : W) 1) :
    1 ≤ (N.chart i).total (bump₁ W) x :=
  le_trans ((bump₁ W).one_of_mem_closedBall (ball_subset_closedBall hx)).ge
    ((N.chart i).total_le (f:=bump₁ W) (fun _ => (bump₁ W).nonneg) x)

/-- The sum of the averages of the bump functions. -/
def total (p : X) : ℝ := ∑ i, N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (bump₁ W) p

theorem total_mem : N.total ∈ N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ)) := by
  have := (N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ))).sum_mem fun i (_ : i ∈ Finset.univ) =>
    av_mem (N := N) (i := i) (ρ := 1) (h := bump₁ W) bump₁_bump
  convert this using 1
  funext p
  rw [total,Finset.sum_apply]

theorem total_inv (g : Γ) (p : X) : N.total (g • p) = N.total p := N.total_mem.2 g p

theorem one_le_total (p : X) : 1 ≤ N.total p := by
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  rw [total_inv]
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  have term : ∀ (j : N.ι) (g : Γ), 0 ≤ N.ext j (bump₁ W) (g⁻¹ • N.c i x) := fun j g =>
    N.ext_nonneg (fun _ => (bump₁ W).nonneg) _
  have av0 : ∀ j, 0 ≤ N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) j (bump₁ W) (N.c i x) := fun j =>
    finsum_nonneg fun g => term j g
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => av0 j) (Finset.mem_univ i))
  have s := single_le_finsum (1 : Γ) (N.av_support (ρ := (1 : Γ →* (ℝ →L[ℝ] ℝ))) i (bump₁ W)
    (N.c i x)) fun g => term i g
  refine le_trans ?_ s
  change 1 ≤ N.ext i (bump₁ W) ((1 : Γ)⁻¹ • N.c i x)
  rw [inv_one,one_smul,ext_at i _ hx']
  exact N.one_le_local i hx

/-- The weights of the partition of unity. -/
def χ (i : N.ι) (x : W) : ℝ := bump₁ W x * (N.total (N.c i x))⁻¹

theorem χ_nonneg (i : N.ι) (x : W) : 0 ≤ N.χ i x :=
  mul_nonneg (bump₁ W).nonneg (inv_nonneg.mpr (zero_le_one.trans (N.one_le_total _)))

theorem χ_off (i : N.ι) {x : W} (hx : x ∉ closedBall (0 : W) 2) : N.χ i x = 0 := by
  rw [χ,bump₁_off hx,zero_mul]

theorem χ_near (i : N.ι) {x : W} (hx : x ∉ closedBall (0 : W) 2) : N.χ i =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using N.χ_off i hy

theorem χ_smooth (i : N.ι) : ContDiff ℝ ∞ (N.χ i) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ closedBall (0 : W) 2
  · have h₁ : ContDiffAt ℝ ∞ (fun x => N.total (N.c i x)) x :=
      (N.total_mem.1 i).contDiffAt (isOpen_ball.mem_nhds (two_sub hx))
    exact (bump₁ W).contDiff.contDiffAt.mul
      (h₁.inv (zero_lt_one.trans_le (N.one_le_total _)).ne')
  · exact contDiffAt_const.congr_of_eventuallyEq (N.χ_near i hx)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →* (V →L[ℝ] V)}

/-- The part of an equivariant function in one chart. -/
def part (i : N.ι) (u : X → V) (x : W) : V := N.χ i x • u (N.c i x)

variable {N}

theorem part_off (i : N.ι) (u : X → V) {x : W} (hx : x ∉ closedBall (0 : W) 2) :
    N.part i u x = 0 := by rw [part,N.χ_off i hx,zero_smul]

theorem part_smooth (i : N.ι) {u : X → V} (hu : u ∈ N.sect ρ) : ContDiff ℝ ∞ (N.part i u) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ closedBall (0 : W) 2
  · exact (N.χ_smooth i).contDiffAt.smul ((hu.1 i).contDiffAt (isOpen_ball.mem_nhds (two_sub hx)))
  · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
    filter_upwards [N.χ_near i hx] with y hy
    rw [part,hy,zero_smul]

theorem part_bump (i : N.ι) {u : X → V} (hu : u ∈ N.sect ρ) : Bump (N.part i u) :=
  ⟨part_smooth i hu,fun _ hx => part_off i u fun h =>
    hx (closedBall_subset_closedBall (by norm_num) h)⟩

/-- An equivariant function is the sum of the averages of its parts. -/
theorem sum_part {u : X → V} (hu : u ∈ N.sect ρ) (p : X) :
    ∑ i, N.av ρ i (N.part i u) p = u p := by
  have T0 : N.total p ≠ 0 := (zero_lt_one.trans_le (N.one_le_total p)).ne'
  have each : ∀ i, N.av ρ i (N.part i u) p =
      (N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (bump₁ W) p*(N.total p)⁻¹) • u p := by
    intro i
    have m : N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (bump₁ W) p • ((N.total p)⁻¹ • u p) =
        ∑ᶠ g : Γ, N.ext i (bump₁ W) (g⁻¹ • p) • ((N.total p)⁻¹ • u p) :=
      ((LinearMap.toSpanSingleton ℝ V ((N.total p)⁻¹ • u p)).toAddMonoidHom).map_finsum
        (av_support (ρ := (1 : Γ →* (ℝ →L[ℝ] ℝ))) i (bump₁ W) p)
    rw [mul_smul,m,av]
    refine finsum_congr fun g => ?_
    by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c i x = g⁻¹ • p
    · obtain ⟨x,hx,ex⟩ := ex
      have t : N.total (N.c i x) = N.total p := by rw [ex,total_inv]
      rw [← ex,ext_at i _ hx,ext_at i _ hx,Rotations.total,Rotations.total,map_sum,Finset.sum_smul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [part,χ,(N.chart i).fixed z x hx,t,map_smul,mul_smul,← hu.2,ex,smul_inv_smul]
    · push Not at ex
      rw [ext_none i _ ex,ext_none i _ ex,map_zero,zero_smul]
  simp_rw [each]
  rw [← Finset.sum_smul,← Finset.sum_mul]
  change (N.total p*(N.total p)⁻¹) • u p = u p
  rw [mul_inv_cancel₀ T0,one_smul]

/-- The parts are bounded by the seminorms. -/
theorem part_bound (ρ : Γ →* (V →L[ℝ] V)) (i : N.ι) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ u : N.sect ρ,
    Below k univ (N.part i u.1) (C*N.nm ρ k u) := by
  obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : W) 2) isOpen_ball two_sub
    (N.χ_smooth i).contDiffOn k
  have M0 := zero_le_one.trans M1
  refine ⟨‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)‖*2^k*M,by positivity,fun u => ?_⟩
  intro j hj x _
  by_cases hx : x ∈ closedBall (0 : W) 2
  · exact Below.bilin isOpen_ball two_sub (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)
      (N.χ_smooth i).contDiffOn (u.2.1 i) hM (nm_spec u k i) j hj x hx
  · have z : N.part i u.1 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [N.χ_near i hx] with y hy
      rw [part,hy,zero_smul]
    rw [(z.iteratedFDeriv ℝ j).self_of_nhds]
    simpa using mul_nonneg (by positivity) (apply_nonneg (N.nm ρ k) u)

end LeanK6.PeriodMaps.Harmonic.Elliptic.Net
end
