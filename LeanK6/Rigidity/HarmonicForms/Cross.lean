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

public import LeanK6.Rigidity.HarmonicForms.Interior

@[expose] public section

set_option autoImplicit false

/-! §4.1. The second order operator on a product of functions. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

theorem Twice.unique {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    {b c b' c' : V} (h : Twice f b c) (h' : Twice f b' c') : b = b' ∧ c = c' := by
  obtain ⟨f',f₀,f₁,f₂⟩ := h
  obtain ⟨g',g₀,g₁,g₂⟩ := h'
  have e : f' =ᶠ[𝓝 0] g' := by
    filter_upwards [f₁,g₁] with t h₁ h₂ using h₁.unique h₂
  exact ⟨by rw [← f₀,← g₀]; exact e.self_of_nhds,f₂.unique (g₂.congr_of_eventuallyEq e)⟩

universe u
variable {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {V₁ V₂ V₃ : Type u} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- The product of the gradients. -/
def cross (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : W → W →L[ℝ] W) (u : W → V₁) (v : W → V₂) (x : W) : V₃ :=
  ∑ i, T (fderiv ℝ u x (a x (stdOrthonormalBasis ℝ W i))) (fderiv ℝ v x (stdOrthonormalBasis ℝ W i))

theorem Frame.cross {κ : Type*} [Fintype κ] {a : W → W →L[ℝ] W} {x : W} {ξ : κ → W}
    (h : Frame (a x) ξ) (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (u : W → V₁) (v : W → V₂) :
    ∑ k, T (fderiv ℝ u x (ξ k)) (fderiv ℝ v x (ξ k)) = cross T a u v x :=
  h.trace (stdOrthonormalBasis ℝ W) (T.bilinearComp (fderiv ℝ u x) (fderiv ℝ v x))

theorem lapl_bilin (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {a : W → W →L[ℝ] W} {x : W}
    (symm : ∀ v w, ⟪a x v,w⟫ = ⟪v,a x w⟫) (pos : ∀ v, 0 ≤ ⟪a x v,v⟫) {u : W → V₁} {v : W → V₂}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lapl a (fun z => T (u z) (v z)) x =
      T (lapl a u x) (v x) + (2 : ℝ) • cross T a u v x + T (u x) (lapl a v x) := by
  obtain ⟨ξ,hξ⟩ := exists_frame symm pos
  have s : ContDiffAt ℝ 2 (fun z => T (u z) (v z)) x :=
    (T.contDiff.contDiffAt.comp x hu).clm_apply hv
  have each : ∀ k, hess (fun z => T (u z) (v z)) x (ξ k) (ξ k) =
      T (hess u x (ξ k) (ξ k)) (v x) + (2 : ℝ) • T (fderiv ℝ u x (ξ k)) (fderiv ℝ v x (ξ k)) +
        T (u x) (hess v x (ξ k) (ξ k)) := by
    intro k
    have h₁ := twice_line s (ξ k)
    have h₂ := (twice_line hu (ξ k)).bilin T (twice_line hv (ξ k))
    have := (h₁.unique h₂).2
    simpa only [zero_smul,add_zero] using this
  rw [← hξ.lapl,← hξ.lapl,← hξ.lapl,← hξ.cross]
  simp_rw [each]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.smul_sum,map_sum]
  congr 2
  · exact (map_sum (ContinuousLinearMap.apply ℝ V₃ (v x)) (fun k => T (hess u x (ξ k) (ξ k)))
      Finset.univ).symm
  · exact (map_sum (T (u x)) _ _).symm

variable {U : Set W} (oU : IsOpen U)
include oU

theorem smooth_cross (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {a : W → W →L[ℝ] W} (ha : ContDiffOn ℝ ∞ a U)
    {u : W → V₁} {v : W → V₂} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (cross T a u v) U := by
  have h : ∀ i, ContDiffOn ℝ ∞ (fun x => T (fderiv ℝ u x (a x (stdOrthonormalBasis ℝ W i)))
      (fderiv ℝ v x (stdOrthonormalBasis ℝ W i))) U := fun i =>
    (T.contDiff.comp_contDiffOn ((smooth_fderiv oU hu).clm_apply (smooth_apply oU ha _))).clm_apply
      (smooth_apply oU (smooth_fderiv oU hv) _)
  have s := ContDiffOn.sum (s := Finset.univ) fun i _ => h i
  exact s

/-- A linear map applied to a vector, with bounds for both. -/
theorem below_eval {B : Set W} (hU : B ⊆ U) {f : W → V₁ →L[ℝ] V₂} {g : W → V₁}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {k : ℕ} {M M' : ℝ} (h : Below k B f M)
    (h' : Below k B g M') : Below k B (fun x => f x (g x)) (2^k*M*M') := by
  have := Below.bilin oU hU (ContinuousLinearMap.id ℝ (V₁ →L[ℝ] V₂)) hf hg h h'
  intro j hj x hx
  refine (this j hj x hx).trans ?_
  have M0 := h.nonneg hx
  have M0' := h'.nonneg hx
  have n := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V₁ →L[ℝ] V₂)
  calc _ ≤ 1*2^k*M*M' := by gcongr
    _ = _ := by ring

theorem below_cross {B : Set W} (hU : B ⊆ U) (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {a : W → W →L[ℝ] W}
    (ha : ContDiffOn ℝ ∞ a U) {u : W → V₁} {v : W → V₂} (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) {k : ℕ} {Ma M M' : ℝ} (hMa : Below k B a Ma)
    (h : Below k B (fderiv ℝ u) M) (h' : Below k B (fderiv ℝ v) M') :
    Below k B (cross T a u v) (finrank ℝ W*(‖T‖*2^k*(2^k*M*Ma)*M')) := by
  have each : ∀ i, Below k B (fun x => T (fderiv ℝ u x (a x (stdOrthonormalBasis ℝ W i)))
      (fderiv ℝ v x (stdOrthonormalBasis ℝ W i))) (‖T‖*2^k*(2^k*M*Ma)*M') := fun i => by
    have b1 := ((stdOrthonormalBasis ℝ W).norm_eq_one i).le
    exact Below.bilin oU hU T ((smooth_fderiv oU hu).clm_apply (smooth_apply oU ha _))
      (smooth_apply oU (smooth_fderiv oU hv) _)
      (below_eval oU hU (smooth_fderiv oU hu) (smooth_apply oU ha _) h
        (below_apply oU ha hU b1 hMa)) (below_apply oU (smooth_fderiv oU hv) hU b1 h')
  have s := Below.sum oU hU Finset.univ (fun i _ =>
    (T.contDiff.comp_contDiffOn ((smooth_fderiv oU hu).clm_apply (smooth_apply oU ha _))).clm_apply
      (smooth_apply oU (smooth_fderiv oU hv) _)) fun i _ => each i
  refine Below.mono s le_rfl subset_rfl (le_of_eq ?_)
  simp

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
