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
public import LeanK6.SphereIntegrality.WeightProfiles.SmoothWeights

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
variable {f g : S.Values ℝ} {d e : S.Values (Covec D.E)}

theorem zero_constant {a : X → ℝ} (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (p : X) :
    let _ := D.top
    (∀ᶠ x in 𝓝 p, HasFDerivAt (a ∘ D.c x) (0 : Covec D.E) 0) →
    ∀ᶠ y in 𝓝 p, a y = a p := by
  let _ := D.top
  dsimp only
  rw [← Chart.center D p,eventually_map,eventually_map]
  intro k
  have u : ∀ᶠ z in 𝓝 (0:D.E), HasFDerivAt (a ∘ D.c p) (0 : Covec D.E) z := by
    filter_upwards [k,ball_mem_nhds _ (D.pos p)] with z h b
    have v : HasFDerivAt (a ∘ D.c (D.c p z)) (0 : Covec D.E) (Chart.change D (D.c p z) 1 p z) := by
      rw [Chart.shift_zero]; exact h
    have j := v.comp z (Chart.at_point b).2.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at j
    apply j.congr_of_eventuallyEq
    filter_upwards [Chart.change_smooth (p := D.c p z) (g := 1) (mem_ball_self (D.pos _)) b
      (by rw [one_smul,D.centre])] with y hy
    simp only [Function.comp_apply,← hy.2.2,one_smul]
  obtain ⟨R,e,g⟩ := Metric.mem_nhds_iff.mp u
  filter_upwards [ball_mem_nhds (0:D.E) e] with z h
  simpa only [Function.comp_apply,D.centre] using isOpen_ball.is_const_of_fderiv_eq_zero
    (𝕜 := ℝ) (f := a ∘ D.c p) (convex_ball _ _).isPreconnected
    (fun w m => (g m).differentiableAt.differentiableWithinAt)
    (fun w m => (g m).fderiv) h (mem_ball_self e)

variable [FiniteDimensional K W]

theorem zero_estimate (h : S.BranchJet f 0 x) {ε : ℝ} (a : 0 < ε) :
    let _ := D.top
    ∀ᶠ y in 𝓝 x, ∀ i, |f y i - f x (S.branch x y i)| ≤ ε * ‖Chart.back D x y‖ := by
  have := S.plain
  let _ := D.top
  have k (j : S.ι x) : ∀ᶠ y in 𝓝 x, |S.mean x j f y - f x j| ≤ ε/2 * ‖Chart.back D x y‖ := by
    have d : HasFDerivAt (S.mean x j f ∘ D.c x) 0 0 := HasStrictFDerivAt.hasFDerivAt (h.deriv j)
    rw [← Chart.center D x,eventually_map]
    filter_upwards [d.isLittleO.bound (half_pos a),ball_mem_nhds _ (D.pos x)] with z e m
    rw [Chart.back_c m]
    simpa only [Function.comp_apply,D.centre,S.mean_self,show ∀ x : D.E, (0 : Covec D.E) x = 0 from fun _ => rfl,
      sub_zero,Real.norm_eq_abs] using e
  filter_upwards [eventually_all.mpr k,h.thin.mean_diff (half_pos a)] with y l b i
  have r := b i
  rw [abs_sub_comm] at r
  exact (abs_sub_le _ _ _).trans ((add_le_add r (l _)).trans_eq (by ring))

def deviation (S : Profile D ρ N) (p : X) (f : S.Values ℝ) (x : X) (i : S.ι x) :=
  |f x i - f p (S.branch p x i)|

def worst (S : Profile D ρ N) (p : X) (f : S.Values ℝ) (x : X) :=
  (Finset.univ : Finset (S.ι x)).sup' univ_nonempty (S.deviation p f x)

omit [FiniteDimensional K W] [IsUltrametricDist K] in
theorem worst_le (S : Profile D ρ N) (p : X) (f : S.Values ℝ) (x : X) (i : S.ι x) :
    S.deviation p f x i ≤ S.worst p f x := Finset.le_sup' _ (Finset.mem_univ _)

omit [FiniteDimensional K W] [IsUltrametricDist K] in
theorem worst_attains (S : Profile D ρ N) (p : X) (f : S.Values ℝ) (x : X) :
    ∃ i, S.worst p f x = S.deviation p f x i := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (S.deviation p f x)
  exact ⟨_,e⟩

theorem worst_deriv (h : S.BranchJet f 0 x) :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, S.branch p y = S.branch p x ∘ S.branch x y) →
    HasFDerivAt (S.worst p f ∘ D.c x) (0 : Covec D.E) 0 := by
  have := S.plain
  let _ := D.top
  dsimp only
  intro k
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε a
  have q : ∀ᶠ y in 𝓝 x, |S.worst p f y - S.worst p f x| ≤ ε * ‖Chart.back D x y‖ := by
    filter_upwards [zero_estimate h a,k,S.onto x] with y b ky o
    have u (i : S.ι y) : |S.deviation p f y i - S.deviation p f x (S.branch x y i)| ≤
        ε * ‖Chart.back D x y‖ := by
      simp only [deviation,ky,Function.comp_apply]
      apply (abs_abs_sub_abs_le _ _).trans
      rw [sub_sub_sub_cancel_right]
      exact b i
    apply abs_sub_le_iff.mpr
    constructor
    · obtain ⟨i,e⟩ := S.worst_attains p f y
      exact (sub_le_sub e.le (S.worst_le p f x _)).trans (abs_le.mp (u i)).2
    obtain ⟨i,e⟩ := S.worst_attains p f x
    obtain ⟨j,rfl⟩ := o i
    exact (sub_le_sub e.le (S.worst_le p f y j)).trans (by linarith only [(abs_le.mp (u j)).1])
  rw [← Chart.center D x,eventually_map] at q
  filter_upwards [q,ball_mem_nhds _ (D.pos x)] with z g m
  simpa only [Function.comp_apply,D.centre,show ∀ x : D.E, (0 : Covec D.E) x = 0 from fun _ => rfl,sub_zero,Real.norm_eq_abs,
    Chart.back_c m] using g

theorem branch_constant :
    let _ := D.top
    (∀ᶠ y in 𝓝 p, S.BranchJet f 0 y) →
    ∀ᶠ y in 𝓝 p, ∀ i, f y i = f p (S.branch p y i) := by
  have := S.plain
  let _ := D.top
  dsimp only
  intro h
  have e : S.worst p f p = 0 := by
    obtain ⟨i,k⟩ := S.worst_attains p f p
    simp [k,deviation]
  have u := zero_constant (a := S.worst p f) D p ((h.and (S.compose p)).mono
    fun _ a => worst_deriv a.1 a.2)
  filter_upwards [u] with y k i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((S.worst_le p f y i).trans_eq (k.trans e)))

theorem branch_diff :
    let _ := D.top
    (∀ᶠ y in 𝓝 p, S.BranchJet f d y) → (∀ᶠ y in 𝓝 p, S.BranchJet g d y) →
    ∀ᶠ y in 𝓝 p, ∀ i, f y i - g y i = f p (S.branch p y i) - g p (S.branch p y i) := by
  let _ := D.top
  dsimp only
  intro h k
  apply branch_constant (f := f-g)
  filter_upwards [h,k] with y a b
  simpa only [sub_self] using a.sub b

end Profile

end Tilt
end SphereIntegrality
end
