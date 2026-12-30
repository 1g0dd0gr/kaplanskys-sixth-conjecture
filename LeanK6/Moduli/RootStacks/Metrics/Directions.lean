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
public import LeanK6.Moduli.RootStacks.Metrics.Immersion
public import LeanK6.Moduli.RootStacks.Metrics.Phase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Harmonic
open Algebraic RootAlgebra Moduli Moduli.RootCurve RootSpace
open CategoryTheory

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)] {C : Tree m}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

theorem coordinates {P : E → Room m r} {q : E → Slice C r ℂ}
    (c : ContinuousAt P x) (e : ∀ᶠ z in 𝓝 x, (P z).base = (q z).frame.curve)
    (h : Immerses (fun z => (q z).encode) x) :
    Immerses (fun z => C.coordinates (P z).label.proj) x := by
  let u := fun V : C.Node => phase (P x) C (.inr (Tree.cut V))
  have ne (V) : u V ≠ 0 := by
    have w : u V ^ r = 1 := phase_pow (P x) e.self_of_nhds _
    exact fun t => zero_ne_one (by rw [← w,t,zero_pow (NeZero.ne r)])
  let a : C.Data → Coordinates C → ℂ := fun y =>
    Sum.elim y.1 (fun V => y.2 V / u V)
  have ha : Differentiable ℂ a := by
    apply differentiable_pi.mpr
    rintro (j|V)
    · exact (differentiable_apply j).comp differentiable_fst
    · have l : Differentiable ℂ (fun y : C.Data => y.2 V) :=
        (differentiable_apply V).comp differentiable_snd
      change Differentiable ℂ (fun y : C.Data => y.2 V / u V)
      simp only [div_eq_mul_inv]
      exact l.mul_const _
  have hg : ContDiffAt ℂ ω (fun z => C.coordinates (P z).label.proj) x := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (parameters_near c e)
    apply ContDiffAt.prodMk
    · exact contDiffAt_pi.mpr fun j => contDiffAt_pi.mp h.hol (.inl j)
    · exact contDiffAt_pi.mpr fun V =>
        contDiffAt_const.mul (contDiffAt_pi.mp h.hol (.inr V))
  apply h.read hg a (ha _)
  filter_upwards [parameters_near c e] with z hz
  rw [hz]
  funext i
  cases i with
  | inl j => rfl
  | inr V =>
    change (q z).root V = u V * (q z).root V / u V
    exact (mul_div_cancel_left₀ _ (ne V)).symm

theorem normalize {f : E → Labelled m r} (c : ContinuousAt f x)
    (a : (f x).proj ∈ C.vicinity)
    (h : Immerses (fun z => C.coordinates (f z).proj) x) :
    Immerses (((immersed Fact.out).normal (f x)).ε ∘ f) x := by
  let N := (immersed Fact.out).normal (f x)
  let v := fun z => C.coordinates (((kahler Fact.out).c (f x) z).proj)
  have d := (stack_criterion Fact.out c a).mpr h.hol
  apply h.read d v
  · change DifferentiableAt ℂ v (N.ε (f x))
    rw [N.zero]
    exact (kahler_coordinates Fact.out a).differentiableAt (by simp)
  · filter_upwards [c (N.ε.open_source.mem_nhds N.src)] with z hz
    exact congrArg (fun y : Labelled m r => C.coordinates y.proj) (N.ε.left_inv hz).symm

end LeanK6.Divisibility.RootMetric
end
