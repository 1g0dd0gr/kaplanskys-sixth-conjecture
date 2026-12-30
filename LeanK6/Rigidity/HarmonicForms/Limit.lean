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

public import LeanK6.Rigidity.HarmonicForms.Transfer
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

/-! §4.1. Limits along an ultrafilter of functions all of whose
derivatives are bounded: the limit is smooth and its derivatives are the
limits of the derivatives. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped ContDiff

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set W}

theorem exists_lim {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (𝒰 : Ultrafilter ℕ) {f : ℕ → V} {M : ℝ} (h : ∀ m, ‖f m‖ ≤ M) :
    ∃ l, ‖l‖ ≤ M ∧ Tendsto f 𝒰 (𝓝 l) := by
  obtain ⟨l,hl,t⟩ := (isCompact_closedBall (0 : V) M).ultrafilter_le_nhds (𝒰.map f) (by
    refine le_principal_iff.mpr ?_
    have : ∀ᶠ m in (𝒰 : Filter ℕ), f m ∈ closedBall (0 : V) M :=
      Eventually.of_forall fun m => mem_closedBall_zero_iff.mpr (h m)
    exact this)
  exact ⟨l,mem_closedBall_zero_iff.mp hl,t⟩

/-- The limit is differentiable, with the limit of the derivatives. -/
theorem limit_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (oU : IsOpen U)
    (𝒰 : Ultrafilter ℕ) {f : ℕ → W → V} (smooth : ∀ m, ContDiffOn ℝ ∞ (f m) U) {M : ℝ}
    (hM : ∀ m, Below 2 U (f m) M) {g : W → V} (hg : ∀ x ∈ U, Tendsto (fun m => f m x) 𝒰 (𝓝 (g x)))
    {g' : W → W →L[ℝ] V} (hg' : ∀ x ∈ U, Tendsto (fun m => fderiv ℝ (f m) x) 𝒰 (𝓝 (g' x)))
    {x : W} (hx : x ∈ U) : HasFDerivAt g (g' x) x := by
  have M0 : 0 ≤ M := (hM 0).nonneg hx
  obtain ⟨δ,pδ,hδ⟩ := Metric.isOpen_iff.mp oU x hx
  have key : ∀ y ∈ ball x δ, ‖g y-g x-g' x (y-x)‖ ≤ M*‖y-x‖^2 := by
    intro y hy
    set s := closedBall x ‖y-x‖ with hs
    have sU : s ⊆ U := (closedBall_subset_ball (mem_ball_iff_norm.mp hy)).trans hδ
    have xs : x ∈ s := mem_closedBall_self (norm_nonneg _)
    have ys : y ∈ s := mem_closedBall_iff_norm.mpr le_rfl
    have fin : ∀ m, ‖f m y-f m x-fderiv ℝ (f m) x (y-x)‖ ≤ M*‖y-x‖^2 := by
      intro m
      have d₁ : ∀ z ∈ s, HasFDerivWithinAt (f m) (fderiv ℝ (f m) z) s z := fun z hz =>
        (((smooth m).contDiffAt (oU.mem_nhds (sU hz))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt
      have sm : ContDiffOn ℝ ∞ (fderiv ℝ (f m)) U :=
        (smooth m).fderiv_of_isOpen oU (by norm_num)
      have d₂ : ∀ z ∈ s, HasFDerivWithinAt (fderiv ℝ (f m)) (fderiv ℝ (fderiv ℝ (f m)) z) s z :=
        fun z hz => ((sm.contDiffAt (oU.mem_nhds (sU hz))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt
      have b₂ : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ (f m)) z‖ ≤ M := fun z hz =>
        (below_succ.mp (below_succ.mp (hM m)).2).2.point (sU hz)
      have b₁ : ∀ z ∈ s, ‖fderiv ℝ (f m) z-fderiv ℝ (f m) x‖ ≤ M*‖y-x‖ := fun z hz =>
        ((convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le d₂ b₂ xs hz).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) M0)
      have := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' d₁ b₁ xs ys
      refine this.trans (le_of_eq (by ring))
    have t : Tendsto (fun m => ‖f m y-f m x-fderiv ℝ (f m) x (y-x)‖) 𝒰
        (𝓝 ‖g y-g x-g' x (y-x)‖) := by
      have t₁ : Tendsto (fun m => fderiv ℝ (f m) x (y-x)) 𝒰 (𝓝 (g' x (y-x))) :=
        ((ContinuousLinearMap.apply ℝ V (y-x)).continuous.tendsto _).comp (hg' x hx)
      exact (((hg y (sU ys)).sub (hg x hx)).sub t₁).norm
    exact le_of_tendsto t (Eventually.of_forall fin)
  have o : (fun y => g y-g x-g' x (y-x)) =O[𝓝 x] fun y => ‖y-x‖^2 := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [ball_mem_nhds x pδ] with y hy
    rw [norm_pow,norm_norm]; exact key y hy
  have h₀ := o.hasFDerivAt (𝕜 := ℝ) (by norm_num)
  have h₁ : HasFDerivAt (fun y => g x+g' x (y-x)) (g' x) x := by
    have : HasFDerivAt (fun y => g' x (y-x)) (g' x) x :=
      (g' x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    exact this.const_add (g x)
  have h₂ := h₀.add h₁
  rw [zero_add] at h₂
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change g y = g y-g x-g' x (y-x)+(g x+g' x (y-x))
  abel

/-- The limit is smooth and all derivatives converge. -/
theorem limit_smooth (oU : IsOpen U) [FiniteDimensional ℝ W] (𝒰 : Ultrafilter ℕ) (k : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (f : ℕ → W → V), (∀ m, ContDiffOn ℝ ∞ (f m) U) → (∀ k, ∃ M, ∀ m, Below k U (f m) M) →
      ∀ g : W → V, (∀ x ∈ U, Tendsto (fun m => f m x) 𝒰 (𝓝 (g x))) →
        ContDiffOn ℝ k g U ∧ ∀ x ∈ U,
          Tendsto (fun m => iteratedFDeriv ℝ k (f m) x) 𝒰 (𝓝 (iteratedFDeriv ℝ k g x)) := by
  induction k with
  | zero =>
    intro V _ _ _ f smooth bd g hg
    obtain ⟨M,hM⟩ := bd 2
    have M1 : ∀ x ∈ U, ∃ l, Tendsto (fun m => fderiv ℝ (f m) x) 𝒰 (𝓝 l) := fun x hx => by
      obtain ⟨l,-,hl⟩ := exists_lim 𝒰 fun m =>
        (below_succ.mp ((hM m).mono (by norm_num : 0+1 ≤ 2) subset_rfl le_rfl)).2.point hx
      exact ⟨l,hl⟩
    choose! g' hg' using M1
    refine ⟨?_,fun x hx => ?_⟩
    · rw [Nat.cast_zero,contDiffOn_zero]
      exact fun x hx =>
        (limit_deriv oU 𝒰 smooth hM hg hg' hx).continuousAt.continuousWithinAt
    · have := hg x hx
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ W V).symm.continuous.tendsto _).comp this
  | succ k ih =>
    intro V _ _ _ f smooth bd g hg
    obtain ⟨M,hM⟩ := bd 2
    have M1 : ∀ x ∈ U, ∃ l, Tendsto (fun m => fderiv ℝ (f m) x) 𝒰 (𝓝 l) := fun x hx => by
      obtain ⟨l,-,hl⟩ := exists_lim 𝒰 fun m =>
        (below_succ.mp ((hM m).mono (by norm_num : 0+1 ≤ 2) subset_rfl le_rfl)).2.point hx
      exact ⟨l,hl⟩
    choose! g' hg' using M1
    have d : ∀ x ∈ U, HasFDerivAt g (g' x) x := fun x hx =>
      limit_deriv oU 𝒰 smooth hM hg hg' hx
    have e : ∀ x ∈ U, fderiv ℝ g x = g' x := fun x hx => (d x hx).fderiv
    obtain ⟨s,t⟩ := ih (W →L[ℝ] V) (fun m => fderiv ℝ (f m))
      (fun m => (smooth m).fderiv_of_isOpen oU (by norm_num)) (fun k => by
        obtain ⟨M,hM⟩ := bd (k+1)
        exact ⟨M,fun m => (below_succ.mp (hM m)).2⟩) (fderiv ℝ g) (fun x hx => by
          rw [e x hx]; exact hg' x hx)
    refine ⟨?_,fun x hx => ?_⟩
    · rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen oU]
      exact ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt,
        fun h => by simp at h,s⟩
    · simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k W V).symm.continuous.tendsto _).comp
        (t x hx)

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →* (V →L[ℝ] V)}

/-- An equivariant function which is smooth on the unit balls is smooth. -/
theorem sect_of_ball {u : X → V} (h : ∀ i, ContDiffOn ℝ ∞ (fun x => u (N.c i x)) (ball 0 2))
    (e : ∀ g p, u (g • p) = ρ g (u p)) : u ∈ N.sect ρ := by
  refine ⟨fun j y hy => ?_,e⟩
  obtain ⟨g,i,x,hx,ex⟩ := N.cover (N.c j y)
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  obtain ⟨φ,U,oU,yU,-,φy,sφ,-,eq,-⟩ := N.change i j g x hx' y hy ex.symm
  have h₁ : ContDiffAt ℝ ∞ (fun z => ρ g (u (N.c i (φ z)))) y := by
    refine (ρ g).contDiff.contDiffAt.comp y ?_
    refine ContDiffAt.comp (g := fun x => u (N.c i x)) y ?_ (sφ.contDiffAt (oU.mem_nhds yU))
    rw [φy]
    exact (h i).contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hx))
  refine (h₁.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [oU.mem_nhds yU] with z hz
  rw [eq z hz]; exact e g _

/-- A family bounded in all seminorms has a limit along an ultrafilter. -/
theorem compact [FiniteDimensional ℝ V] (𝒰 : Ultrafilter ℕ) (u : ℕ → N.sect ρ)
    (bd : ∀ k, ∃ M, ∀ m, N.nm ρ k (u m) ≤ M) : ∃ v : N.sect ρ,
      (∀ p, Tendsto (fun m => (u m).1 p) 𝒰 (𝓝 (v.1 p))) ∧
      ∀ k i, ∀ x ∈ ball (0 : W) 2, Tendsto (fun m => iteratedFDeriv ℝ k (fun z => (u m).1 (N.c i z)) x)
        𝒰 (𝓝 (iteratedFDeriv ℝ k (fun z => v.1 (N.c i z)) x)) := by
  obtain ⟨M,hM⟩ := bd 0
  have each : ∀ p, ∃ l, Tendsto (fun m => (u m).1 p) 𝒰 (𝓝 l) := by
    intro p
    obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
    obtain ⟨l,-,hl⟩ := exists_lim 𝒰 (f := fun m => (u m).1 (N.c i x)) fun m =>
      ((nm_spec (u m) 0 i).point (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))).trans
        (hM m)
    refine ⟨ρ g l,?_⟩
    simp only [(u _).2.2 g]
    exact ((ρ g).continuous.tendsto _).comp hl
  choose v hv using each
  have eq : ∀ g p, v (g • p) = ρ g (v p) := fun g p => by
    refine tendsto_nhds_unique (hv (g • p)) ?_
    simp only [(u _).2.2 g]
    exact ((ρ g).continuous.tendsto _).comp (hv p)
  have main := fun k i => limit_smooth (U := ball (0 : W) 2) isOpen_ball 𝒰 k V
    (fun m z => (u m).1 (N.c i z)) (fun m => ((u m).2.1 i).mono (ball_subset_ball (by norm_num)))
    (fun k => by
      obtain ⟨M,hM⟩ := bd k
      exact ⟨M,fun m => (nm_spec (u m) k i).mono le_rfl ball_subset_closedBall (hM m)⟩)
    (fun z => v (N.c i z)) (fun x _ => hv _)
  refine ⟨⟨v,sect_of_ball (fun i => contDiffOn_infty.mpr fun k => (main k i).1) eq⟩,hv,
    fun k i x hx => (main k i).2 x hx⟩

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
