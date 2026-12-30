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

public import LeanK6.LinkInvariants.AmbientIsotopy.Control
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox.Ambient
open Set Function Filter Topology
open scoped NNReal

structure Shift (E : Type*) [NormedAddCommGroup E] where
  displacement : E → E
  lip : LipschitzWith (1 / 2 : ℝ≥0) displacement
  outside : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → displacement x = 0

section Extend

variable {D E : Type*} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def threshold (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ℝ≥0 := (lipschitzExtensionConstant E)⁻¹ / 2

theorem threshold_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < (threshold E : ℝ) :=
  NNReal.coe_pos.mpr (div_pos (inv_pos.mpr (lipschitzExtensionConstant_pos E)) (by norm_num))

theorem extension_constant (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : lipschitzExtensionConstant E * threshold E = 1 / 2 := by
  rw [threshold, ← mul_div_assoc, mul_inv_cancel₀ (lipschitzExtensionConstant_pos E).ne']

theorem extend_drift {X Y : D → E} (hx : Continuous X) (hy : Continuous Y) (hi : Injective X)
    (hb : RelativeBound (threshold E) X Y) :
    ∃ d : Shift E, ∀ p, d.displacement (X p) = Y p - X p := by
  let K := threshold E
  have hk : 0 < (K : ℝ) := threshold_pos E
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hx.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hy.fun_sub hx).continuousOn
  let R := A + |B| / (K : ℝ) + 1
  let d := Function.extend X (fun p => Y p - X p) (fun _ => (0 : E))
  have din (p : D) : d (X p) = Y p - X p := hi.extend_apply _ _ p
  have dout (y : E) (hy' : R ≤ ‖y‖) : d y = 0 := by
    apply Function.extend_apply'
    rintro ⟨p, rfl⟩
    have hpos : 0 ≤ |B| / (K : ℝ) := by positivity
    unfold R at hy'
    linarith only [hA p trivial, hy', hpos]
  have mix (p : D) (y : E) (hy' : R ≤ ‖y‖) :
      dist (d (X p)) (d y) ≤ K * dist (X p) y := by
    rw [din, dout y hy', dist_zero_right]
    refine (hB p trivial).trans ((le_abs_self B).trans ((div_le_iff₀' hk).mp ?_))
    have hdist := norm_sub_norm_le y (X p)
    rw [← dist_eq_norm, dist_comm] at hdist
    unfold R at hy'
    linarith only [hA p trivial, hy', hdist]
  have hl : LipschitzOnWith K d (range X ∪ {y | R ≤ ‖y‖}) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x (⟨p, rfl⟩ | hx') y (⟨q, rfl⟩ | hy')
    · rw [din, din]
      exact hb p q
    · exact mix p y hy'
    · rw [dist_comm, dist_comm x]
      exact mix q x hx'
    · rw [dout _ hx', dout _ hy', dist_self]
      exact mul_nonneg hk.le dist_nonneg
  obtain ⟨g, hgl, hge⟩ := hl.extend_finite_dimension
  change LipschitzWith (lipschitzExtensionConstant E * threshold E) g at hgl
  rw [extension_constant] at hgl
  have hgo (x : E) (h : R ≤ ‖x‖) : g x = 0 :=
    (hge (Or.inr h)).symm.trans (dout x h)
  exact ⟨⟨g, hgl, R, hgo⟩, fun p => (hge (Or.inl (mem_range_self p))).symm.trans (din p)⟩

end Extend

namespace Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Shift E)

def act (u : unitInterval) (x : E) : E := x + u.val • d.displacement x

@[simp] theorem act_zero (x : E) : d.act 0 x = x := by
  rw [act, Set.Icc.coe_zero, zero_smul, add_zero]

theorem act_eq_self {x : E} (h : d.displacement x = 0) (u : unitInterval) : d.act u x = x := by
  rw [act, h, smul_zero, add_zero]

theorem continuous_act : Continuous (uncurry d.act) :=
  continuous_snd.add ((continuous_subtypeVal.comp continuous_fst).smul
    (d.lip.continuous.comp continuous_snd))

theorem scaled (u : unitInterval) (x y : E) :
    dist (u.val • d.displacement x) (u.val • d.displacement y) ≤
      (1 / 2 : ℝ≥0) * dist x y := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg u.2.1]
  exact (mul_le_of_le_one_left dist_nonneg u.2.2).trans (d.lip.dist_le_mul x y)

theorem lip_act (u : unitInterval) : LipschitzWith (3 / 2 : ℝ≥0) (d.act u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := d.scaled u x y
  unfold act
  refine (dist_add_add_le _ _ _ _).trans ?_
  push_cast at h ⊢
  linarith

theorem lower_act (u : unitInterval) : AntilipschitzWith 2 (d.act u) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h := d.scaled u x y
  have h' := dist_sub_sub_le (d.act u x) (u.val • d.displacement x)
    (d.act u y) (u.val • d.displacement y)
  unfold act at h' ⊢
  rw [add_sub_cancel_right, add_sub_cancel_right] at h'
  push_cast at h ⊢
  linarith

theorem bijective_act [CompleteSpace E] (u : unitInterval) : Bijective (d.act u) := by
  refine ⟨(d.lower_act u).injective, ?_⟩
  intro y
  let f : E → E := fun x => y - u.val • d.displacement x
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    unfold f
    rw [dist_sub_left]
    exact d.scaled u x z
  let x := ContractingWith.fixedPoint f hf
  have he : y - u.val • d.displacement x = x := hf.fixedPoint_isFixedPt
  exact ⟨x, (sub_eq_iff_eq_add.mp he).symm⟩

end Shift

end LeanK6.Divisibility.LinkApprox.Ambient
