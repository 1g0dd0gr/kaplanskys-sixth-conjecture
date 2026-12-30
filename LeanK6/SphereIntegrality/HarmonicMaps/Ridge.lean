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

public import LeanK6.SphereIntegrality.HarmonicMaps.Average
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The cutoff function

`ridge c` is a smooth maximum of the squares of the averages of the list `c`, with a
term favoring labellings with fewer classes. Near a list with coincidences, the value
depends only on the averages over coinciding entries. See `gr_gram` and `gr_near` in
`LeanK6/SphereIntegrality/HarmonicMaps/Gram.lean`. The second derivative is bounded
(`ridge_second`), and far away the cutoff agrees up to a constant with the squared
norm of the averages (`ridge_large`).
-/
noncomputable section
namespace HarmonicMaps.Coincide
open Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {η : Type} [Fintype η] [DecidableEq η] {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V]

instance : Nonempty (η → η) := ⟨id⟩

section Instances
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- The operator norm for a continuous linear map on a space of lists. -/
instance listNorm : NormedAddCommGroup ((η → V) →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
instance listSpace : NormedSpace ℝ ((η → V) →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
end Instances

/-- The scale at which the gain is at least three. -/
def big (η : Type) [Fintype η] : ℝ := 3*(4*(Fintype.card η : ℝ)^2+1)
theorem big_pos : 0 < big η := by unfold big; positivity

/-- The value of a labelling. -/
def val (c : η → V) (f : η → η) : ℝ := big η*(sq (avg f c)+spare f)

/-- The cutoff function. -/
def ridge (c : η → V) : ℝ := (big η)⁻¹*crest (val c)

theorem val_gain {f : η → η} {c : η → V} {i j : η} (e : c i = c j) (h : f i ≠ f j) : ∃ g, val c f+3 ≤ val c g := by
  obtain ⟨g,hg⟩ := gain e h
  refine ⟨g,?_⟩
  have := mul_le_mul_of_nonneg_left hg (big_pos (η := η)).le
  have k : big η*(4*(Fintype.card η : ℝ)^2+1)⁻¹ = 3 := by
    rw [big,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [mul_add,k] at this
  exact this

/-- The average as a continuous map. -/
def avgL (f : η → η) : (η → V) →L[ℝ] (η → V) := LinearMap.toContinuousLinearMap (avg f)
/-- The inner product of two lists. -/
def dot (η V : Type) [Fintype η] [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (η → V) →L[ℝ] (η → V) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ).bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i)
theorem dot_apply (c e : η → V) : dot η V c e = ∑ i, ⟪c i,e i⟫ := by
  rw [dot,_root_.sum_apply,_root_.sum_apply]; rfl
theorem dot_self (c : η → V) : dot η V c c = sq c := by
  rw [dot_apply,sq]; exact sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _

theorem sq_smooth : ContDiff ℝ ∞ (sq : (η → V) → ℝ) :=
  ContDiff.sum fun i _ => (contDiff_apply (𝕜 := ℝ) (F' := fun _ : η => V) i).norm_sq ℝ

theorem avg_smooth (f : η → η) : ContDiff ℝ ∞ (avg f : (η → V) → (η → V)) := (avgL (V := V) f).contDiff

theorem val_smooth : ContDiff ℝ ∞ (val : (η → V) → (η → η) → ℝ) := by
  refine contDiff_pi.mpr fun f => ?_
  have : ContDiff ℝ ∞ fun c : η → V => sq (avg f c) := sq_smooth.comp (avg_smooth f)
  exact contDiff_const.mul (this.add contDiff_const)

theorem ridge_smooth : ContDiff ℝ ∞ (ridge : (η → V) → ℝ) := contDiff_const.mul (crest_smooth.comp val_smooth)

theorem val_cont' (f : η → η) : Continuous fun c : η → V => val c f :=
  (continuous_apply f).comp val_smooth.continuous

theorem ridge_neg (c : η → V) : ridge (-c) = ridge c := by
  rw [ridge,ridge]; congr 2; funext f
  rw [val,val,map_neg]; congr 2
  exact sum_congr rfl fun i _ => by rw [Pi.neg_apply,norm_neg]

theorem ridge_convex : ConvexOn ℝ Set.univ (ridge : (η → V) → ℝ) := by
  have s : ConvexOn ℝ Set.univ (sq : (η → V) → ℝ) := by
    refine ⟨convex_univ,fun x _ y _ p q hp hq pq => ?_⟩
    simp only [sq,smul_eq_mul]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := ((convexOn_norm (convex_univ (E := V) (𝕜 := ℝ))).pow (fun _ _ => norm_nonneg _) 2).2
      (Set.mem_univ (x i)) (Set.mem_univ (y i)) hp hq pq
    simpa using this
  have h := crest_convex (V := η → V) (a := fun f c => val c f) fun f =>
    (((s.comp_linearMap (avg f)).add_const (spare f)).smul big_pos.le)
  exact h.smul (inv_nonneg.mpr (big_pos (η := η)).le)

end HarmonicMaps.Coincide
