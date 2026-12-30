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
public import LeanK6.Moduli.RootStacks.AnalyticComparison.Curves
public import LeanK6.Moduli.MarkedSpheres.Criterion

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

variable (a : Room m r) {U : Slice C r ℂ}

def phase (C : Tree m) (k : Index m) : ℂ :=
  rescale Fact.out a.key C a.label.proj k * a.iso.scale k

theorem phase_base (e : a.base = U.frame.curve) : forget a.label.proj = U.base.curve :=
  a.iso.eq.symm.trans (congrArg RootCurve.base e)

theorem phase_zone (e : a.base = U.frame.curve) : a.label.proj ∈ C.vicinity :=
  Tree.mem_locus.mp ((phase_base a e).symm ▸ U.base.curve_mem)

theorem phase_pow (e : a.base = U.frame.curve) (k : Index m) : phase a C k ^ r = 1 := by
  have h := a.iso.linear k
  rw [congrArg RootCurve.tree e,congrArg RootCurve.coeff e] at h
  change (1 : ℂ) * a.iso.scale k ^ r = changeAt Fact.out C a.key (forget a.label.proj) k * 1 at h
  rw [one_mul,mul_one] at h
  rw [phase,mul_pow,rescale_power _ a.mem (phase_zone a e),h,
    change_trans _ (Tree.mem_locus.mpr a.mem) (Tree.mem_locus.mpr (phase_zone a e))
      (Tree.mem_locus.mpr a.mem),change_self _ _ (Tree.mem_locus.mpr a.mem)]

theorem phase_shape (e : a.base = U.frame.curve) :
    (C.coordinates a.label.proj).1 = U.shape := by
  rw [Tree.coordinates, phase_base a e, U.base.curve_recover]
  rfl

theorem phase_node (e : a.base = U.frame.curve) (V : C.Node) :
    (C.coordinates a.label.proj).2 V = phase a C (.inr (Tree.cut V)) * U.root V := by
  have h := a.iso.sections (.inr (Tree.cut V))
  rw [congrArg RootCurve.sectionVal e] at h
  change a.iso.scale _ * U.sectionVal (.inr (Tree.cut V)) =
    localRoot a.key a.label.proj (.inr (Tree.cut V)) at h
  rw [U.section_node] at h
  rw [phase,mul_assoc,h,rescale_section Fact.out a.mem (phase_zone a e)]
  simp only [localRoot,Sum.elim_inr,Cut.sectionRoot,Tree.cut,dite_eq_left V.val.property]
  rfl

variable {Y : Type} [TopologicalSpace Y] {x : Y} {P : Y → Room m r}
    {q : Y → Slice C r ℂ}

theorem phase_near (h : ContinuousAt P x) (e : ∀ᶠ z in 𝓝 x, (P z).base = (q z).frame.curve)
    (k : Index m) : ∀ᶠ z in 𝓝 x, phase (P z) C k = phase (P x) C k := by
  have u : ∀ᶠ z in 𝓝 x, (P z).key = (P x).key :=
    (Room.cont_key.continuousAt.comp h) (isOpen_discrete {(show Label m from (P x).key)}
      |>.mem_nhds (Set.mem_singleton _))
  have d := Labelled.isCoveringMap.continuous.continuousAt.comp
    (Room.cont_label.continuousAt.comp h)
  have b := phase_zone (P x) e.self_of_nhds
  have a : ContinuousAt (fun z => phase (P z) C k) x := by
    refine (((rescale_continuous Fact.out (P x).mem b k).comp
      (f:=fun z => (P z).label.proj) d).mul ((Room.cont_iso k).continuousAt.comp h)).congr ?_
    filter_upwards [u] with z hz
    simp only [phase,hz]
    rfl
  have w := phase_pow (P x) e.self_of_nhds k
  have ne : phase (P x) C k ≠ 0 := fun t => zero_ne_one (by
    rw [← w,t,zero_pow (NeZero.ne r)])
  obtain ⟨f,hf,hx,_,_⟩ := exists_branch r ne
  filter_upwards [e,a (f.open_source.mem_nhds hx)] with z ez hz
  exact f.injOn hz hx (by rw [hf,hf,phase_pow (P z) ez k,w])

theorem parameters_near (h : ContinuousAt P x)
    (e : ∀ᶠ z in 𝓝 x, (P z).base = (q z).frame.curve) :
    ∀ᶠ z in 𝓝 x, C.coordinates (P z).label.proj =
      ((q z).shape,fun V => phase (P x) C (.inr (Tree.cut V)) * (q z).root V) := by
  have l := Filter.eventually_all.mpr (fun V : C.Node => phase_near h e (.inr (Tree.cut V)))
  filter_upwards [l,e] with z hz g
  exact Prod.ext (phase_shape _ g) (funext fun V =>
    (phase_node _ g V).trans (congrArg (fun u => u * (q z).root V) (hz V)))

end LeanK6.Divisibility.RootMetric
end
