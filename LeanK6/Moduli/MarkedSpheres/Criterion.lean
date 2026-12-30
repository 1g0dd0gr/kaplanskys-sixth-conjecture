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

public import LeanK6.Moduli.MarkedSpheres.SlopeAtlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Line
open scoped ContDiff
open Metric

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {C : Tree m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E}
variable {x : E → Stable m r}

theorem normal_criterion {X : Type} [TopologicalSpace X] (S : Immersed X)
    {f : E → X} (hf : ContinuousAt f u) :
    (∀ i, Holo (fun z => S.y i (f z)) u) ↔
      ContDiffAt ℂ ω ((S.normal (f u)).ε ∘ f) u := by
  let p := f u
  let N := S.normal p
  let π := ContinuousLinearMap.adjoint N.ι.toContinuousLinearMap
  have src : p ∈ N.ε.source := N.src
  have small : (0 : S.E) ∈ ball 0 N.r := mem_ball_self N.pos
  constructor
  · intro h
    have o : ∀ i, her (lft (S.y i p)) (lft (S.y i (f u))) ≠ 0 := fun i => her_lft _
    have reg := π.contDiff.contDiffAt.comp u (S.near_smooth h o)
    apply reg.congr_of_eventuallyEq
    have c := N.ε.continuousAt src
    have t : N.ε (f u) ∈ ball 0 N.r := N.zero.symm ▸ small
    filter_upwards [hf.eventually (N.ε.open_source.mem_nhds src),
      (c.comp (f:=f) hf).eventually (isOpen_ball.mem_nhds t)] with z a b
    change N.ε (f z) = π (S.near p (f z))
    have q := N.eq _ b
    change π (S.near p (N.ε.symm (N.ε (f z)))) = _ at q
    rw [N.ε.left_inv a] at q
    exact q.symm
  intro h i
  have g := N.holo (N.ε p) (by rw [N.zero]; exact small) i
  apply (g.comp (φ:=N.ε ∘ f) h).congr
  filter_upwards [hf.eventually (N.ε.open_source.mem_nhds src)] with z a
  exact congrArg (S.y i) (N.ε.left_inv a).symm

theorem stack_criterion (hm : 2 ≤ m) {p : E → Labelled m r} (hp : ContinuousAt p u)
    (e : (p u).proj ∈ C.vicinity) :
    ContDiffAt ℂ ω (((immersed hm).normal (p u)).ε ∘ p) u ↔
      ContDiffAt ℂ ω (fun z => C.coordinates (p z).proj) u := by
  have a : ContinuousAt (fun z => (p z).proj) u :=
    Labelled.isCoveringMap.continuous.continuousAt.comp hp
  rw [← normal_criterion _ hp]
  constructor
  · intro h
    have d : RegularSlopes (fun z => (p z).proj) u := fun i k j => h (i,k,j)
    exact (d.regular a e).coordinates
  intro h i
  have b : Regular C (fun z => (p z).proj) u := ⟨e,a,h⟩
  exact b.slopes i.1 i.2.1 i.2.2

theorem kahler_coordinates (hm : 2 ≤ m) {p : Labelled m r} (e : p.proj ∈ C.vicinity) :
    ContDiffAt ℂ ω (fun z => C.coordinates (((kahler hm).c p z).proj)) 0 := by
  let S := immersed (r:=r) hm
  have l : ContinuousAt ((kahler hm).c p) 0 :=
    (S.normal p).ε.continuousAt_symm ((S.normal p).sub (mem_ball_self (S.normal p).pos))
  have h : RegularSlopes (fun z => ((kahler hm).c p z).proj) 0 :=
    fun i k j => slope_holo hm p (i,k,j)
  have a : ContinuousAt (fun z => ((kahler hm).c p z).proj) 0 :=
    Labelled.isCoveringMap.continuous.continuousAt.comp l
  exact (h.regular a (C:=C) (by rw [Elliptic.ClosedHermitianForm.centre];exact e)).coordinates

end LeanK6.Divisibility.Moduli
end
