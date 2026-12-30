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

public import LeanK6.Moduli.MarkedSpheres.Smoothing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable (C : Tree m) {S T : Cluster m} {i k j : Fin m}

theorem tends_in_chart (h : i ≠ j) (v : S ∈ C.vertices) (hi : i ∈ S) (hk : k ∈ S)
    (hj : j ∈ S) (visible : C.point S k ≠ C.point S i ∨ C.point S j ≠ C.point S i) :
    Tendsto (fun t => ((normalize (C.markings t) i k j : ℂ) : OnePoint ℂ))
      (𝓝[≠] (0 : ℂ)) (𝓝 (quot (C.point S k - C.point S i) (C.point S j - C.point S i))) := by
  have ct := (quot_continuousAt (visible.imp sub_ne_zero.mpr sub_ne_zero.mpr)).tendsto
  have a := (C.scaled_continuous S i k).tendsto 0
  have b := (C.scaled_continuous S i j).tendsto 0
  rw [C.scaled_zero v hi hk] at a
  rw [C.scaled_zero v hi hj] at b
  refine ((ct.comp (a.prodMk_nhds b)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [C.eventually_separated h,self_mem_nhdsWithin] with t ht h₀
  have ne := sub_ne_zero.mpr (Ne.symm ht)
  rw [C.factor v hi hj] at ne
  have nz : t ≠ 0 := h₀
  change quot (C.scaled S i k t) (C.scaled S i j t) = _
  rw [quot_of_ne (right_ne_zero_of_mul ne),OnePoint.coe_eq_coe,normalize,C.factor v hi hj,
    C.factor v hi hk,mul_div_mul_left _ _ (pow_ne_zero _ nz)]

theorem limit (i k j : Fin m) :
    Tendsto (fun t => ((normalize (C.markings t) i k j : ℂ) : OnePoint ℂ))
      (𝓝[≠] (0 : ℂ)) (𝓝 (C.coord i k j)) := by
  by_cases h : i = j
  · subst j
    simp [normalize]
  have f := C.fork h
  rw [f.formula]
  by_cases hk : k ∈ C.join i j
  · have L := C.tends_in_chart h f.vertex f.left hk f.right (.inr f.split.symm)
    rw [quot_of_ne (sub_ne_zero.mpr f.split.symm)] at L
    rw [ite_eq_left hk]
    exact L
  have g := C.fork (show i ≠ k from fun e => hk (e ▸ f.left))
  have sub : C.join i j ⊂ C.join i k := by
    have no : ¬ C.join i k ⊆ C.join i j := fun s => hk (s g.right)
    exact ⟨(C.nested f.vertex g.vertex f.left g.left).resolve_right no,no⟩
  have L := C.tends_in_chart h g.vertex g.left g.right (sub.1 f.right) (.inl g.split.symm)
  have same := C.constant f.vertex g.vertex sub f.right f.left
  rw [same,sub_self,quot,ite_eq_left rfl] at L
  rwa [ite_eq_right hk]

theorem exists_stable (r : ℕ) [NeZero r] : ∃ x : Stable m r, project x = C.coord := by
  have closed := (isCompact_range (project_continuous (m:=m) (r:=r))).isClosed
  have L : Tendsto (fun t i k j => ((normalize (C.markings t) i k j : ℂ) : OnePoint ℂ))
      (𝓝[≠] (0 : ℂ)) (𝓝 C.coord) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k =>
      tendsto_pi_nhds.mpr fun j => C.limit i k j
  refine closed.mem_of_tendsto L ?_
  filter_upwards [C.eventually_injective] with t ht
  obtain ⟨u,hu⟩ := project_conf r _ ht
  exact ⟨u.toStable,hu⟩

theorem realizes (r : ℕ) [NeZero r] : ∃ x : Stable m r, (reconstruct x).Iso C := by
  obtain ⟨x,hx⟩ := C.exists_stable r
  exact ⟨x,iso_of_coord ((reconstruct_coord x).trans hx)⟩

end Tree

variable [NeZero r]

def forget (x : Stable m r) : Curves m := (reconstruct x).classOf

theorem coords_forget (x : Stable m r) : Curves.coords (forget x) = project x :=
  reconstruct_coord x

theorem forget_surjective (r : ℕ) [NeZero r] :
    Function.Surjective (forget (m:=m) (r:=r)) := by
  rintro ⟨C⟩
  obtain ⟨x,h⟩ := C.realizes r
  exact ⟨x,Quotient.sound h⟩

theorem same_curve {x y : Stable m r} : forget x = forget y ↔ project x = project y := by
  rw [← coords_forget,← coords_forget,Curves.injective.eq_iff]

end LeanK6.Divisibility.Moduli
end
