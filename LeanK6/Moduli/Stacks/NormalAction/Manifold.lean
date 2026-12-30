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

public import LeanK6.Moduli.Stacks.NormalAction.Stabilizer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


structure Manifold where
  M : Cover
  metric : Model M
  plain : ∀ p, Subsingleton (metric.K.chart p).G
  rotates : LinearAction metric.K
  simple : letI := metric.K.top
           SimplyConnectedSpace M.space

namespace Manifold
variable (X : Manifold)

abbrev K := X.metric.K
abbrev E := X.K.E

instance top : TopologicalSpace X.M.space := X.K.top
instance t2 : T2Space X.M.space := X.K.t2
instance simply : SimplyConnectedSpace X.M.space := X.simple
instance inhabited : Nonempty X.M.space := X.metric.ne
instance move : ContinuousConstSMul X.M.group X.M.space := ⟨X.K.smul_cont⟩

abbrev atlas := Action.atlas X.M

theorem compact (x : X.M.space) : ∃ L : Set X.M.space, IsCompact L ∧ L ∈ 𝓝 x := by
  let r := X.K.r x / 2
  have e : r < X.K.r x := half_lt_self (X.K.pos _)
  refine ⟨X.K.c x '' closedBall 0 r,(isCompact_closedBall _ _).image_of_continuousOn
    ((X.K.cont x).mono (closedBall_subset_ball e)),?_⟩
  exact mem_of_superset ((X.K.image x _ (ball_subset_ball e.le) isOpen_ball).mem_nhds
    ⟨0,mem_ball_self (half_pos (X.K.pos _)),X.K.centre x⟩) (image_mono ball_subset_closedBall)

theorem nearby (x y : X.M.space) :
    ∀ᶠ z : X.M.space × X.M.space in 𝓝 (x,y), ∀ g : X.M.group, g • z.2 = z.1 → g • y = x := by
  obtain ⟨L,k,a⟩ := X.compact x
  obtain ⟨N,l,b⟩ := X.compact y
  have t (g : X.M.group) :
      ∀ᶠ z : X.M.space × X.M.space in 𝓝 (x,y), g • z.2 = z.1 → g • y = x := by
    by_cases e : g • y = x
    · exact .of_forall fun _ _ => e
    have h : Continuous (fun z : X.M.space × X.M.space => (g • z.2,z.1)) :=
      ((X.K.smul_cont g).comp continuous_snd).prodMk continuous_fst
    filter_upwards [h.continuousAt.preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds (x:=(g • y,x)) e)] with z hz using fun q => (hz q).elim
  filter_upwards [prod_mem_nhds a b,(eventually_all_finite (X.K.proper _ (k.union l))).mpr
    (fun g _ => t g)] with z h e g r
  exact e g ⟨_,Or.inr h.2,by rw [r];exact Or.inl h.1⟩ r

theorem finite (p : X.M.space) : {g : X.M.group | g • p = p}.Finite :=
  (X.K.proper _ (isCompact_singleton (x:=p))).subset (fun _ h => ⟨p,rfl,h⟩)

end Manifold

end LeanK6.Divisibility.NormalAction
end

