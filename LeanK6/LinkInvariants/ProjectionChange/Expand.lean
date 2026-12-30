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

public import LeanK6.LinkInvariants.ProjectionChange.Zoom
public import LeanK6.LinkInvariants.ProjectionChange.Map

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


variable {S T : Stereo} {q x y : E3}

def expand (S T : Stereo) (q : E3) (a : ℝ) := zoom (change S T) (tangent S T q) q a

theorem expand_inj (p : S.back q ≠ T.pole)
    (u : S.back (focus q a x) ≠ T.pole) (v : S.back (focus q a y) ≠ T.pole)
    (h : expand S T q a x = expand S T q a y) : x = y := by
  by_cases e : a = 0
  · subst a
    simp only [expand,zoom_zero] at h
    exact sub_left_inj.mp (tangent_inj p h)
  simp only [expand,zoom,ite_eq_right e] at h
  apply focus_inj q e
  apply change_inj u v
  exact sub_left_inj.mp (smul_right_injective _ (inv_ne_zero e) h)

theorem focus_deriv (q x : E3) (a : ℝ) :
    HasFDerivAt (focus q a) (a • ContinuousLinearMap.id ℝ E3) x :=
  (((hasFDerivAt_id (𝕜:=ℝ) x).sub_const q).const_smul a).const_add q

theorem expand_deriv (u : S.back (focus q a x) ≠ T.pole) :
    HasFDerivAt (expand S T q a) (tangent S T (focus q a x)) x := by
  by_cases e : a = 0
  · subst a
    have g : expand S T q 0 = (fun x => tangent S T q x - tangent S T q q) := by
      funext z
      rw [expand,zoom_zero,map_sub]
    rw [g,focus_zero]
    exact (tangent S T q).hasFDerivAt.sub_const _
  have g : expand S T q a =
      a⁻¹ • (fun z => change S T (focus q a z) - change S T q) := by
    funext z
    rw [expand,zoom,ite_eq_right e]
    rfl
  rw [g]
  have h := (((change_deriv u).comp x (focus_deriv q x a)).sub_const (change S T q)).const_smul a⁻¹
  have m (B : End3) : a⁻¹ • B.comp (a • ContinuousLinearMap.id ℝ E3) = B := by
    apply ContinuousLinearMap.ext
    intro z
    change a⁻¹ • B (a • z) = B z
    rw [map_smul,inv_smul_smul₀ e]
  rw [m] at h
  exact h

theorem expand_family {L : C1Link C E3} (V : LinkApprox.Framing L)
    (p : S.back q ≠ T.pole) (u : ∀ i t r, S.back (focus q r (L.curve i t)) ≠ T.pole) :
    Family (imageCore L (expand S T q))
      (imageVector V (fun r x => tangent S T (focus q r x))) := by
  refine family_map V (fun i c d s t => expand_inj p (u c s i) (u d t i))
    (fun i c t => tangent_inj (u c t i)) (fun i c t => expand_deriv (u c t i)) ?_ ?_
  · intro c
    apply continuous_iff_continuousAt.mpr
    intro y
    exact zoom_tends (change_deriv p) (continuous_fst.tendsto y)
      (((L.smooth c).continuous.comp continuous_snd).tendsto y)
      (change_deriv (u _ _ _)).continuousAt
  intro c
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (change_smooth (u c y.2 y.1)).tendsto.comp
    (focus_tends q (continuous_fst.tendsto y)
      (((L.smooth c).continuous.comp continuous_snd).tendsto y))

end LeanK6.Divisibility.StereoChange
end

