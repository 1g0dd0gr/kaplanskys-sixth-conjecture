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

public import LeanK6.Moduli.RootStacks.Atlases.Locations
public import LeanK6.Rigidity.BoundaryForms.Curves

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))

namespace Room

def labels (g : C(ℝ, Room m r)) : C(ℝ, Labelled m r) :=
  ⟨fun t => (g t).label, cont_label.comp g.continuous⟩

def bases (g : C(ℝ, Room m r)) : C(ℝ, (atlas m r).Obj) :=
  ⟨fun t => (g t).base, cont_base.comp g.continuous⟩

theorem restrict_curve {Y : Type*} [TopologicalSpace Y] {U : Set Y} (o : IsOpen U)
    (f : ℝ → Y) (h : Continuous f) (a : f 0 ∈ U) :
    ∃ g : C(ℝ,U), ∀ᶠ t in 𝓝 (0:ℝ), (g t).val = f t := by
  obtain ⟨d,hd,e⟩ := Metric.mem_nhds_iff.mp (h.continuousAt.preimage_mem_nhds (o.mem_nhds a))
  rw [Real.ball_eq_Ioo] at e
  have l : -d/2 < 0 := by linarith
  have r : 0 < d/2 := by linarith
  let c := Set.projIcc (-d/2) (d/2) (l.trans r).le
  have b (t : ℝ) : f (c t) ∈ U := e
    ⟨lt_of_lt_of_le (by linarith : 0-d < -d/2) (c t).property.1,
      lt_of_le_of_lt (c t).property.2 (by linarith : d/2 < 0+d)⟩
  refine ⟨⟨_,(h.comp (continuous_subtypeVal.comp continuous_projIcc)).subtype_mk b⟩,?_⟩
  filter_upwards [Icc_mem_nhds l r] with t ht
  change f (c t) = _
  rw [show c t = ⟨t,ht⟩ from Set.projIcc_of_mem _ ht]

theorem local_curve (x : Room m r) (p : C(ℝ, Labelled m r)) (hp : p 0 = x.label)
    (s : ℝ → Index m → ℂ) (hs : Continuous s) (hs0 : s 0 = x.iso.scale) :
    ∃ g : C(ℝ, Room m r), g 0 = x ∧ (∀ᶠ t in 𝓝 (0:ℝ), labels g t = p t ∧ (g t).iso.scale = s t) := by
  let z : ℝ → Labelled m r × (Index m → ℂ) := fun t => (p t, s t)
  have h0 : z 0 ∈ domain r x.key x.base.tree := by
    simp only [z,hp,hs0]
    exact ⟨x.mem,mem_other x,x.iso.ne⟩
  obtain ⟨f,hf⟩ := restrict_curve (domain_open x.key x.base.tree) z
    (p.continuous.prodMk hs) h0
  let g : C(ℝ, Room m r) := ⟨fun t => ((coordinates x.key x.base.tree).symm (f t)).val,
    continuous_subtypeVal.comp ((coordinates _ _).symm.continuous.comp f.continuous)⟩
  have k (t : ℝ) (e : (f t).val = z t) :
      labels g t = p t ∧ (g t).iso.scale = s t :=
    ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have q := k 0 hf.self_of_nhds
  exact ⟨g,equal rfl rfl (q.1.trans hp) (q.2.trans hs0),hf.mono k⟩

theorem velocities (x : Room m r) (v : (Ω).K.E) (w : Index m → ℂ) :
    ∃ g : C(ℝ, Room m r), g 0 = x ∧ Line hm (labels g) v ∧
      HasDerivAt (fun t => (g t).iso.scale) w 0 := by
  obtain ⟨p,hp,ξ,hξ,h0,he⟩ := exists_line hm x.label v
  let s := fun t : ℝ => x.iso.scale + t • w
  have hd : HasDerivAt s w 0 := by
    simpa only [s,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x.iso.scale
  obtain ⟨g,hg,h⟩ := local_curve x p hp s
    (continuous_const.add (continuous_id.smul continuous_const)) (by simp [s])
  refine ⟨g,hg,⟨ξ,hξ,h0,?_⟩,hd.congr_of_eventuallyEq (h.mono fun _ t => t.2)⟩
  rw [h.self_of_nhds.1]
  filter_upwards [h,he] with t ht e
  exact ht.1.trans e

end Room

end LeanK6.Divisibility.RootSpace
end

