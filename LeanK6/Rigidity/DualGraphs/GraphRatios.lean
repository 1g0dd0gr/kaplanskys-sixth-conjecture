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

public import LeanK6.Rigidity.DualGraphs.GraphGeneric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 190000

namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology
open LeanK6.Divisibility Moduli
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z} {m : ℕ}

namespace PoleChart
variable (R : PoleChart T m) {B C P : T.Component} {i j k : Fin m} {a b d : J}

open LeanK6.PeriodMaps.Spheres

def ratios (t : ℂ) : Ratios m := fun i k j =>
  ((Moduli.normalize (R.affine t) i k j : ℂ) : OnePoint ℂ)

theorem reading_limit (hi : i ∈ R.region B) :
    Tendsto (R.screen B i) (𝓝 (0 : ℂ)) (𝓝 (R.tree.point (R.region B) i)) := by
  rw [R.point]
  exact (R.analytic hi).continuousAt

theorem local_limit {U : Finset (Fin m)} (hU : U ∈ R.tree.vertices)
    (hi : i ∈ U) (hk : k ∈ U) (hj : j ∈ U) (n : i ≠ j)
    (v : R.tree.point U k ≠ R.tree.point U i ∨ R.tree.point U j ≠ R.tree.point U i) :
    Tendsto (fun t => R.ratios t i k j) (𝓝[≠] (0 : ℂ))
      (𝓝 (quot (R.tree.point U k - R.tree.point U i)
        (R.tree.point U j - R.tree.point U i))) := by
  obtain ⟨B,hB⟩ := R.vertices.surjective ⟨U,hU⟩
  have e : R.region B = U := congrArg Subtype.val hB
  subst U
  have u := (R.reading_limit hk).sub (R.reading_limit hi)
  have w := (R.reading_limit hj).sub (R.reading_limit hi)
  have ct := (quot_continuousAt (v.imp sub_ne_zero.mpr sub_ne_zero.mpr)).tendsto
  refine ((ct.comp (u.prodMk_nhds w)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [regular T] with t h
  change quot (R.screen B k t - R.screen B i t) (R.screen B j t - R.screen B i t) = _
  have ne := R.gain_ne B h
  rw [R.difference hi hk h,R.difference hi hj h,quot_of_ne
    (mul_ne_zero ne (sub_ne_zero.mpr ((R.affine_injective h).ne n.symm))),
    mul_div_mul_left _ _ ne]
  rfl

theorem ratio_limit (i k j : Fin m) :
    Tendsto (fun t => R.ratios t i k j) (𝓝[≠] (0 : ℂ)) (𝓝 (R.tree.coord i k j)) := by
  by_cases n : i = j
  · subst j
    simp [ratios,Moduli.normalize]
  have f := R.tree.fork n
  rw [f.formula]
  by_cases h : k ∈ R.tree.join i j
  · have l := R.local_limit f.vertex f.left h f.right n (.inr f.split.symm)
    rw [quot_of_ne (sub_ne_zero.mpr f.split.symm)] at l
    rw [ite_eq_left h]
    exact l
  have g := R.tree.fork (show i ≠ k from fun e => h (e ▸ f.left))
  have sub : R.tree.join i j ⊂ R.tree.join i k := by
    have no : ¬ R.tree.join i k ⊆ R.tree.join i j := fun s => h (s g.right)
    exact ⟨(R.tree.nested f.vertex g.vertex f.left g.left).resolve_right no,no⟩
  have l := R.local_limit g.vertex g.left g.right (sub.1 f.right) n (.inl g.split.symm)
  have same := R.tree.constant f.vertex g.vertex sub f.right f.left
  rw [same,sub_self,quot,ite_eq_left rfl] at l
  rwa [ite_eq_right h]

def smooth (t : ℂ) (h : Regular T t) : Curves m :=
  Moduli.forget (Moduli.project_conf 1 _ (R.affine_injective h)).choose.toStable

def curve (t : ℂ) : Curves m := if h : Regular T t then R.smooth t h else R.tree.classOf

theorem curve_zero : R.curve 0 = R.tree.classOf := by
  rw [curve,dite_eq_right (show ¬ Regular T 0 from fun h => h.ne rfl)]

theorem curve_ratios {t : ℂ} (h : Regular T t) : (R.curve t).coords = R.ratios t := by
  rw [curve,dite_eq_left h,smooth,Moduli.coords_forget]
  exact (Moduli.project_conf 1 _ (R.affine_injective h)).choose_spec

theorem specialize : Tendsto R.curve (𝓝[≠] (0 : ℂ)) (𝓝 R.tree.classOf) := by
  rw [Moduli.embedding.tendsto_nhds_iff]
  have l : Tendsto R.ratios (𝓝[≠] (0 : ℂ)) (𝓝 R.tree.coord) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k =>
      tendsto_pi_nhds.mpr fun j => R.ratio_limit i k j
  exact l.congr' ((regular T).mono fun _ h => (R.curve_ratios h).symm)

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
