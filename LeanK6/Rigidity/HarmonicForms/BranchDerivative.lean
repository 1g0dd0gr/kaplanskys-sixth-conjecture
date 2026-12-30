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

public import LeanK6.Rigidity.HarmonicForms.OrbitGerms

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


theorem finite_branches {W V ι : Type} [TopologicalSpace W] [TopologicalSpace V] [T2Space V]
    [Fintype ι] {x : W} {f : W → V} {g : ι → W → V}
    (d : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, ContinuousAt (g i) y)
    (h : ∀ᶠ y in 𝓝 x, ∃ i, f y = g i y) :
    ∃ i, ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g i := by
  by_contra e
  have k : ∀ᶠ y in 𝓝 x, ∀ i, ¬ (f =ᶠ[𝓝 y] g i) :=
    eventually_all.mpr fun i => not_not.mp fun u => e ⟨i,u⟩
  obtain ⟨U,u,o,xU⟩ := mem_nhds_iff.mp (d.and (h.and k))
  have shrink (s : Finset ι) : ∃ A : Set W, A ⊆ U ∧ IsOpen A ∧ A.Nonempty ∧
      ∀ y ∈ A, ∀ i ∈ s, f y ≠ g i y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨U,subset_rfl,o,⟨x,xU⟩,fun _ _ i hi => (Finset.notMem_empty i hi).elim⟩
    | insert i s _ ih =>
      obtain ⟨A,a,p,⟨y,hy⟩,l⟩ := ih
      let B := A ∩ {z | f z ≠ g i z}
      have oB : IsOpen B := by
        apply isOpen_iff_mem_nhds.mpr
        rintro z ⟨b,t⟩
        have q := (u (a b)).1
        exact inter_mem (p.mem_nhds b) ((q.1.prodMk_nhds (q.2 i)).eventually
          (isClosed_eq continuous_fst continuous_snd |>.isOpen_compl.mem_nhds t))
      have ne : B.Nonempty := by
        by_contra n
        apply (u (a hy)).2.2 i
        filter_upwards [p.mem_nhds hy] with z hz
        exact by_contra fun t => n ⟨z,hz,t⟩
      refine ⟨B,inter_subset_left.trans a,oB,ne,fun z hz j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | q
      · exact hz.2
      · exact l z hz.1 j q
  obtain ⟨A,a,_,⟨z,hz⟩,q⟩ := shrink Finset.univ
  obtain ⟨i,hi⟩ := (u (a hz)).2.1
  exact q z hz i (Finset.mem_univ i) hi


namespace Rotations

variable {X W V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {c : W → X} {r : ℝ} (R : Rotations ℝ c r)

theorem derivative {f g : V → W} {z : V}
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z)
    (mf : f z ∈ ball 0 r) (mg : g z ∈ ball 0 r) (e : ∀ᶠ x in 𝓝 z, c (f x) = c (g x)) :
    ∃ a : R.G, ∀ v, fderiv ℝ f z v = R.turn a (fderiv ℝ g z v) := by
  let u (a : R.G) := R.turn a ∘ g
  have h (a : R.G) : ContDiffAt ℝ 1 (u a) z := (R.turn a).contDiff.contDiffAt.comp z hg
  have a : ∀ᶠ y in 𝓝 z, ContinuousAt f y ∧ ∀ i, ContinuousAt (u i) y :=
    ((hf.eventually (by simp)).mono fun _ k => k.continuousAt).and
      (eventually_all.mpr fun i => ((h i).eventually (by simp)).mono fun _ k => k.continuousAt)
  have b : ∀ᶠ y in 𝓝 z, ∃ i, f y = u i y := by
    filter_upwards [hf.continuousAt.eventually (isOpen_ball.mem_nhds mf),
      hg.continuousAt.eventually (isOpen_ball.mem_nhds mg),e] with y p q s
    exact R.orbit _ q _ p s.symm
  obtain ⟨i,k⟩ := finite_branches a b
  have d : fderiv ℝ f z = fderiv ℝ (u i) z :=
    close_eq (hf.continuousAt_fderiv one_ne_zero) ((h i).continuousAt_fderiv one_ne_zero)
      (k.mono fun _ j => j.fderiv_eq)
  let T := (R.turn i).toContinuousLinearEquiv.toContinuousLinearMap
  have j : fderiv ℝ (u i) z = T.comp (fderiv ℝ g z) :=
    (T.hasFDerivAt.comp z (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  exact ⟨i,fun v => DFunLike.congr_fun (d.trans j) v⟩

theorem invariant (a : R.G) (hr : 0 < r) (f : X → V) (v : W) :
    fderiv ℝ (f ∘ c) 0 (R.turn a v) = fderiv ℝ (f ∘ c) 0 v := by
  let T := (R.turn a).toContinuousLinearEquiv.toContinuousLinearMap
  by_cases h : DifferentiableAt ℝ (f ∘ c) 0
  · have t : T 0 = 0 := map_zero T
    have k : DifferentiableAt ℝ (f ∘ c) (T 0) := t.symm ▸ h
    have e : (f ∘ c) ∘ T =ᶠ[𝓝 (0:W)] f ∘ c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : (0:W) ∈ ball 0 r)]
        with x hx using congrArg f (R.fixed a _ hx)
    have j := (k.hasFDerivAt.comp (0:W) T.hasFDerivAt).fderiv
    rw [e.fderiv_eq,t] at j
    exact DFunLike.congr_fun j.symm v
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

