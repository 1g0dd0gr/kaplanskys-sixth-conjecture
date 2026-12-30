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
public import LeanK6.SphereIntegrality.FamiliesOfForms.StrictExtension
public import LeanK6.SphereIntegrality.FamiliesOfForms.UniformPair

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}
namespace Data
variable {D : Data A}

def complete (D : Data A) (H : A.Values ℂ) : A.Values ℂ :=
  fun x i => limUnder (𝓝[D.good] x) (A.mean x i H)

namespace Cylinder
variable {Z : D.Cylinder p} [FiniteDimensional ℂ E]

theorem mean_limit (h : x ∈ ball p Z.δ) (i : A.ι x) :
    Tendsto (A.mean x i Z.function) (𝓝[D.good] x) (𝓝 (D.complete Z.function x i)) :=
  (strict_mean h i).limit (base h)

theorem complete_deriv (h : x ∈ ball p Z.δ) (i : A.ι x) :
    HasStrictFDerivAt (A.mean x i (D.complete Z.function)) (A.ξ x i) x := by
  apply (strict_mean h i).extension (base h)
  filter_upwards [mean_tower (D.sub (base h)),isOpen_ball.eventually_mem h] with y t b
  apply (avg.tendsto (A.m y) (A.subfamily x i y)
    (f := fun j => A.mean y j Z.function) (mean_limit b)).congr'
  filter_upwards [t.filter_mono nhdsWithin_le_nhds] with z l using (l Z.function i).symm

theorem first_limit (h : x ∈ ball p Z.δ) (k : PairBound D Z.function x) (i : A.ι x) :
    Tendsto (fun y => Z.function y (A.first x i y)) (𝓝[D.good] x)
      (𝓝 (D.complete Z.function x i)) := by
  obtain ⟨C,c,a⟩ := k
  have m := D.sub (base h)
  have d : Tendsto (fun y => A.mean x i Z.function y - Z.function y (A.first x i y))
      (𝓝[D.good] x) (𝓝 0) := by
    have l : Tendsto (fun y => C*‖y-x‖*2) (𝓝[D.good] x) (𝓝 0) := by
      have b : Continuous (fun y => C*‖y-x‖*2) := by fun_prop
      simpa using (b.tendsto x).mono_left (nhdsWithin_le_nhds (s := D.good))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
      (.of_forall fun _ => norm_nonneg _)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [a,first_near m,subfamily_near m,A.near x m 1 one_pos] with y w e b l n
    rw [mean,← avg.sub_const (A.pos _) (b i)]
    refine avg.norm_le (A.pos _) (b i) fun j f => ?_
    have q := subfamily_mem.mp f
    apply (w n j (A.first x i y) (q.trans (e i).symm)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have p := l j
    have u := l (A.first x i y)
    rw [q] at p
    rw [e] at u
    rw [← dist_eq_norm] at p u ⊢
    exact (dist_triangle_right _ _ (A.ξ x i)).trans (by linarith)
  simpa only [sub_zero,sub_sub_cancel] using (mean_limit h i).sub d

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
