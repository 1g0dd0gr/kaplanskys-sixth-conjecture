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

public import LeanK6.Moduli.MarkedSpheres.RootRates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Line
open scoped ContDiff

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {C : Tree m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E}
variable {x : E → Stable m r}

variable {i j k : Fin m}

omit [NeZero r] in
theorem invert_ratio (p : Stable m r) (ne : i ≠ k) (e : i ≠ j)
    (h : p.val i j k ≠ OnePoint.infty) : p.val i k j = quot 1 (value (p.val i j k)) := by
  have t : Tendsto Roots.toStable (stalk p) (𝓝 p) := tendsto_comap
  have q := (quot_continuousAt (a:=1) (b:=value (p.val i j k)) (.inl one_ne_zero)).tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℂ))).prodMk_nhds (ratio_limit h))
  apply tendsto_nhds_unique_of_eventuallyEq (((coord_continuous i k j).tendsto p).comp t) q
  exact Eventually.of_forall fun v => by
    change ((v.w i k / v.w i j : ℂ) : OnePoint ℂ) = quot 1 (v.w i j / v.w i k)
    rw [quot_of_ne (div_ne_zero (v.ne _ _ e) (v.ne _ _ ne)),one_div,inv_div]

namespace Regular
variable (h : Regular C x u) {U : C.Vertex}
include h

theorem smooth_value (a : C.Fork U.val i j) (b : i ≠ k) (hk : k ∈ U.val) :
    ContDiffAt ℂ ω (fun z => value ((x z).val i k j)) u := by
  let A : Distance m := ⟨i,k,b⟩
  let B : Distance m := ⟨i,j,a.ne⟩
  let V : C.Vertex := ⟨_,(C.fork b).vertex⟩
  have le := (C.fork b).le U.property a.left hk
  have t := h.nested_rate V A (C.fork b) (V:=U) (B:=B) a le
  let d := Tree.orientationRoot r i k / Tree.orientationRoot r i j
  have nz : d ≠ 0 := div_ne_zero (Tree.orientation_ne r i k) (Tree.orientation_ne r i j)
  apply (contDiffAt_const (c:=d⁻¹) |>.mul t).congr_of_eventuallyEq
  filter_upwards [h.near] with z v
  have f := Distance.inside_of_forks (A:=A) (B:=B) (Tree.mem_locus.mpr v) (C.fork b) a le
  exact ((congrArg (d⁻¹ * ·) (f.quotient_of_eq rfl)).trans (inv_mul_cancel_left₀ nz _)).symm

theorem slopes (i k j : Fin m) : Holo (fun z => (x z).val i k j) u := by
  by_cases a : i = j
  · subst j
    exact (holo_const ((0 : ℂ) : OnePoint ℂ) _).congr
      (Eventually.of_forall fun z => Branches.diagonal (x z) _ _)
  by_cases b : i = k
  · subst k
    refine (holo_const ((0 : ℂ) : OnePoint ℂ) _).congr (Eventually.of_forall fun z => ?_)
    have t : Tendsto Roots.toStable (stalk (x z)) (𝓝 (x z)) := tendsto_comap
    apply tendsto_nhds_unique_of_eventuallyEq (((coord_continuous i i j).tendsto (x z)).comp t)
      tendsto_const_nhds
    exact Eventually.of_forall fun v => by
      change ((v.w i i / v.w i j : ℂ) : OnePoint ℂ) = _
      rw [v.diag,zero_div]
  obtain ⟨U,f⟩ := C.common a k
  rcases f with ⟨f,hk⟩|⟨f,hj⟩
  · refine ⟨fun z => (value ((x z).val i k j),1),
      (h.smooth_value f b hk).prodMk contDiffAt_const,
      fun e => one_ne_zero (congrArg Prod.snd e),?_⟩
    filter_upwards [h.near] with z v
    have ne := Tree.mem_vicinity.mp v i j a k (by rw [f.join_eq];exact hk)
    rw [quot_of_ne one_ne_zero,div_one,coe_value ne]
  refine ⟨fun z => (1,value ((x z).val i j k)),
    contDiffAt_const.prodMk (h.smooth_value f a hj),
    fun e => one_ne_zero (congrArg Prod.fst e),?_⟩
  filter_upwards [h.near] with z v
  exact invert_ratio (x z) b a (Tree.mem_vicinity.mp v i k b j (by rw [f.join_eq];exact hj))

end Regular

end LeanK6.Divisibility.Moduli
end
