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
public import LeanK6.SphereIntegrality.NormDeformations.Directions
public import LeanK6.SphereIntegrality.LocalDecompositions.Bands
public import LeanK6.SphereIntegrality.LocalDecompositions.Nearby
public import LeanK6.SphereIntegrality.NormDeformations.Supporting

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
open scoped RealInnerProductSpace
open Set HarmonicMaps Metric
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {F : ℂ → Bld K W n} {w : ι → ℂ} {q v p : ℂ} {x ε : ℝ}
    {D B : Pieces K W ι}

def FlatAt (F : ℂ → Bld K W n) (w : ι → ℂ) (v : ℂ) (D : Pieces K W ι) : Prop :=
  ∀ᶠ y in 𝓝 v, D.Ortho (F y) ∧ D.Shifts (F v) (F y) (fun i => ⟪y-v,w i⟫)

namespace FlatAt

omit [IsUltrametricDist K] in
theorem ortho (h : FlatAt F w v D) : D.Ortho (F v) := h.self_of_nhds.1

theorem near (h : FlatAt F w v D) : NearNorm F (𝓝 v) (F v) := by
  have a : NearNorm (fun _ : ℂ => F v) (𝓝 v) (F v) := fun ε he =>
    .of_forall fun _ _ _ => by simpa using he.le
  apply a.step (D := D) (p := fun y i => ⟪y-v,w i⟫)
  · intro i
    have c : Continuous (fun y => ⟪y-v,w i⟫) := by fun_prop
    simpa using c.tendsto v
  filter_upwards [h] with y hy using ⟨h.ortho,hy⟩

theorem cont (h : FlatAt F w v D) {u : W} (hu : u ≠ 0) :
    ContinuousAt (fun y => logN (F y) u) v := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.near _ (half_pos he)] with y hy
  rw [Real.dist_eq]
  exact (hy u hu).trans_lt (half_lt_self he)

theorem support (h : FlatAt F w v D) {u : W} (hu : u ≠ 0) {i : ι}
    (e : (F v).val (D.atIndex i u) = (F v).val u) :
    ∀ᶠ y in 𝓝 v, logN (F v) u + ⟪y-v,w i⟫ ≤ logN (F y) u := by
  have ne := Pieces.active_ne hu e
  filter_upwards [h] with y hy
  have a := logN_mono (F y) ne (hy.1 i u)
  rwa [hy.2.log (D.mem i u) ne,show logN (F v) (D.atIndex i u) = logN (F v) u from
    congrArg Real.log e] at a

theorem bands (h : FlatAt F w (x • p) D) (e : 0 ≤ ε) :
    Pieces.Bands (fun i => ⟪p,w i⟫) ε (fun t : ℝ => F (t • p)) x D := by
  have c : Continuous (fun t : ℝ => t • p) := by fun_prop
  have a := (c.tendsto x).eventually h
  obtain ⟨U,u,o,hx⟩ := _root_.mem_nhds_iff.mp a
  refine ⟨U,o.mem_nhds hx,fun y hy => (u hy).1,?_⟩
  intro r hr s hs lt i v m ne
  have t := ((u hs).2.diff (u hr).2).log m ne
  simp only [Pi.sub_apply,inner_sub_left,real_inner_smul_left] at t
  rw [show logN (F (s • p)) v - logN (F (r • p)) v - (s-r)*⟪p,w i⟫ = 0 by linarith,
    abs_zero]
  exact mul_nonneg (sub_nonneg.mpr lt.le) e

theorem exchange (h : FlatAt F w v D) (e : B.Matches D (F v)) : FlatAt F w v B := by
  filter_upwards [h,e.near h.near] with y hy ey
  exact ⟨ey.ortho hy.1,e.shift ey hy.2⟩

end FlatAt

def FlatDisk (F : ℂ → Bld K W n) (w : ι → ℂ) (T : ℝ) : Prop :=
  ∀ v, ‖v‖ < T → ∃ D, FlatAt F w v D

theorem FlatDisk.support {T : ℝ} (h : FlatDisk F w T) (hv : ‖v‖ < T) (d : FlatAt F w v D)
    {u : W} (hu : u ≠ 0) {i : ι} (e : (F v).val (D.atIndex i u) = (F v).val u)
    (y : ℂ) (hy : ‖y‖ < T) : logN (F v) u + ⟪y-v,w i⟫ ≤ logN (F y) u := by
  apply plane_lower (f := fun v => logN (F v) u) _ _ hv hy (d.support hu e)
  · intro a ha
    obtain ⟨Q,o⟩ := h a ha
    exact o.cont hu
  intro a ha
  obtain ⟨Q,o⟩ := h a ha
  obtain ⟨j,hj⟩ := o.ortho.peak hu
  exact ⟨_,o.support hu hj⟩

end Tilt
end SphereIntegrality
end
