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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Gaps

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
open Set Metric
open scoped Classical
namespace ComplexAnalysis
variable {ι : Type} [Fintype ι] {c : ι → ℝ → ℝ} {s t x y r b : ℝ} {L : ι → Prop}

structure Sweep (c : ι → ℝ → ℝ) (r b : ℝ) : Prop where
  rp : 0 < r
  bp : 0 < b
  tend : ∀ i, Tendsto (c i) (𝓝 0) (𝓝 0)
  state : ∀ s ∈ Ioo 0 b, Function.Injective (fun i => c i s) ∧
    ∀ i, ContinuousAt (c i) s ∧ |c i s| < r

namespace Sweep
variable (h : Sweep c r b)
include h

omit [Fintype ι] in
theorem order {i j : ι} (k : s ∈ Ioo 0 b) (l : t ∈ Ioo 0 b) (m : c i s < c j s) :
    c i t < c j t := by
  by_contra! a
  obtain ⟨w,v,e⟩ := isPreconnected_Ioo.intermediate_value₂ k l
    (f := c i) (g := c j) (fun _ n => ((h.state _ n).2 i).1.continuousWithinAt)
    (fun _ n => ((h.state _ n).2 j).1.continuousWithinAt) m.le a
  exact m.ne (congrArg (fun i => c i s) ((h.state w v).1 e))

theorem propagate {P : ℝ × ℝ → Prop}
    (a : ∀ᶠ w in 𝓝 ((0:ℝ),(0:ℝ)), w.1 ∈ Ioo 0 b → |w.2| < r → FreeLine c w.1 w.2 → P w)
    (k : ∀ s ∈ Ioo 0 b, ∀ x, |x| < r → FreeLine c s x → ∀ᶠ w in 𝓝 (s,x), P w = P (s,x))
    (m : s ∈ Ioo 0 b) (n : |x| < r) (f : FreeLine c s x) : P (s,x) := by
  let L := fun i => c i s < x
  have j : x ∈ gap c L r s := ⟨n,fun i => ⟨id,fun p => lt_of_le_of_ne (le_of_not_gt p) (f i).symm⟩⟩
  have d (t) (v : t ∈ Ioo 0 b) (i i') (e : L i) (z : ¬L i') : c i t < c i' t :=
    h.order m v (lt_trans e ((j.2 i').2 z))
  let W := fun t => ∃ y ∈ gap c L r t, P (t,y)
  have g (t) (v : t ∈ Ioo 0 b) (y) (u : y ∈ gap c L r t) : W t = P (t,y) := by
    apply propext
    refine ⟨?_,fun e => ⟨_,u,e⟩⟩
    rintro ⟨z,l,e⟩
    have q := spread (f := fun w => P (t,w)) (gap_convex c L r t).isPreconnected
      (fun w p => (show Continuous (fun w : ℝ => (t,w)) by fun_prop).continuousAt.eventually
        (k t v w p.1 (gap_free p))) l u
    exact q.mp e
  have l (t) (u : t ∈ Ioo 0 b) : ∀ᶠ w in 𝓝 t, W w = W t := by
    obtain ⟨y,v⟩ := gap_exists h.rp (fun i => ((h.state t u).2 i).2) (d t u)
    filter_upwards [isOpen_Ioo.eventually_mem u,
      gap_near (fun i => ((h.state t u).2 i).1) v,
      (show Continuous (fun w : ℝ => (w,y)) by fun_prop).continuousAt.eventually
        (k t u y v.1 (gap_free v))] with w o p q
    exact (g w o y p).trans (q.trans (g t u y v).symm)
  obtain ⟨ε,p,t⟩ := Metric.eventually_nhds_iff_ball.mp a
  have near (i : ι) : ∀ᶠ z in 𝓝 (0:ℝ), |c i z| < min ε r := by
    have u := (h.tend i).abs
    rw [abs_zero] at u
    exact u.eventually (gt_mem_nhds (lt_min p h.rp))
  have v : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 b ∧ z < ε ∧ ∀ i, |c i z| < min ε r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.bp),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),
      mem_nhdsWithin_of_mem_nhds (eventually_all.mpr near)] with z d e j o using ⟨⟨d,e⟩,j,o⟩
  obtain ⟨z,u,y,e⟩ := v.exists
  obtain ⟨w,q⟩ := gap_exists (lt_min p h.rp) e (d z u)
  have q' : w ∈ gap c L r z := ⟨(lt_min_iff.mp q.1).2,q.2⟩
  have i : (z,w) ∈ ball ((0:ℝ),(0:ℝ)) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos u.1]
    exact ⟨y,(lt_min_iff.mp q.1).1⟩
  rw [← g s m x j,spread isPreconnected_Ioo l m u,g z u w q']
  exact t _ i u q'.1 (gap_free q')

end Sweep
end ComplexAnalysis

end Tilt
end SphereIntegrality
end
