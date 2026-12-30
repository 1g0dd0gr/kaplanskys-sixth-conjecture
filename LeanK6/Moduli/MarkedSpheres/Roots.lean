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

public import LeanK6.Moduli.MarkedSpheres.StableLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable {C : Tree m} {S : Cluster m} {a b i j k : Fin m} {x : Stable m r}

def rootRate (x : Stable m r) (a b i j : Fin m) : ℂ :=
  limUnder (stalk x) fun u => u.w i j / u.w a b

theorem rootRate_symm (x : Stable m r) (a b i j : Fin m) :
    rootRate x a b i j = rootRate x a b j i := by
  unfold rootRate
  exact congrArg (limUnder _) (funext fun u => by rw [u.symm i j])

theorem ratio_limit (h : x.val i k j ≠ OnePoint.infty) :
    Tendsto (fun u : Roots m r => u.w i k / u.w i j) (stalk x) (𝓝 (value (x.val i k j))) := by
  have p : Tendsto Roots.toStable (stalk x) (𝓝 x) := tendsto_comap
  exact (value_continuousAt h).tendsto.comp (((coord_continuous i k j).tendsto x).comp p)

theorem finite_at (e : project x = C.coord) (f : C.Fork S a b) (hi : i ∈ S) :
    x.val a i b ≠ OnePoint.infty :=
  project_finite.mp (by rw [e,f.finite hi]; exact OnePoint.coe_ne_infty _)

theorem rate_via (e : project x = C.coord) (f : C.Fork S a b)
    (g : C.Fork S i a) (hj : j ∈ S) :
    Tendsto (fun u : Roots m r => u.w i j / u.w a b) (stalk x)
      (𝓝 (rootRate x a b i j)) := by
  have p := ratio_limit (finite_at e f g.left)
  have q := ratio_limit (finite_at e g hj)
  have t : Tendsto (fun u : Roots m r => u.w i j / u.w a b) (stalk x)
      (𝓝 (value (x.val i j a) * value (x.val a i b))) := by
    refine (q.mul p).congr fun u => ?_
    rw [u.symm a i,div_mul_div_cancel₀ (u.ne _ _ g.ne)]
  rwa [rootRate,t.limUnder_eq]

theorem rate_limit (e : project x = C.coord) (f : C.Fork S a b) (hi : i ∈ S) (hj : j ∈ S) :
    Tendsto (fun u : Roots m r => u.w i j / u.w a b) (stalk x)
      (𝓝 (rootRate x a b i j)) := by
  rcases ne_or_eq (C.point S i) (C.point S a) with h|h
  · exact rate_via e f ⟨f.vertex,hi,f.left,h⟩ hj
  have g : C.Fork S i b := ⟨f.vertex,hi,f.right,h ▸ f.split⟩
  have he : (fun u : Roots m r => u.w i j / u.w a b) =
      fun u : Roots m r => u.w i j / u.w b a := funext fun u => by rw [u.symm a b]
  rw [rootRate,he]
  exact rate_via e f.symm g hj

variable [NeZero r]

theorem position_limit (e : project x = C.coord) (f : C.Fork S a b) (hi : i ∈ S) :
    Tendsto (fun u : Roots m r => normalize u.confVal a i b) (stalk x)
      (𝓝 (normalize (C.point S) a i b)) := by
  have h := project_tendsto x a i b
  rw [e,f.finite hi] at h
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).mpr h

theorem rate_power (e : project x = C.coord) (f : C.Fork S a b) (hi : i ∈ S) (hj : j ∈ S) :
    ↑(sign i j) / (sign a b : ℂ) * rootRate x a b i j ^ r =
      normalize (C.point S) a j b - normalize (C.point S) a i b := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (((rate_limit e f hi hj).pow r).const_mul _)
    ((position_limit e f hj).sub (position_limit e f hi))
  exact Eventually.of_forall fun u => by
    dsimp only
    rw [normalize,normalize,← sub_div,sub_sub_sub_cancel_right,signed_pow u i j,
      signed_pow u a b,div_pow,div_mul_div_comm]

end LeanK6.Divisibility.Moduli
end
