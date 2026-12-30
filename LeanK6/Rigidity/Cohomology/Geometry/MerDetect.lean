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

public import LeanK6.Rigidity.Cohomology.Geometry.MerBased
public import LeanK6.Rigidity.Cohomology.Geometry.BoundaryLoops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Every full twist occurs. Since conjugating braids may permute the labels, the chart
for a twist may depend on the induced order.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
namespace PointCollisions
variable {l t : ℕ}
open Sheet

open Atlas Filter
open scoped unitInterval
variable {α : Type*} (w : List α)

def affine (f : Band → Conf m) : Prop :=
  ∃ A B : Fin m → ℂ, ∀ z : Band, (f z).val = fun i => A i + B i * z.val

/-- It is enough to test the germ cover on affine ordered configurations. -/
def Near {J : Type*} (U : J → Set (Configuration w)) : Prop :=
  ∀ f : Band → Conf w.length, affine f →
    ∃ i, ∃ N ∈ 𝓝 (0:ℂ), ∀ z : Band, z.val ∈ N → cproj w (f z) ∈ U i

variable {w} {J : Type*} (U : J → Set (Configuration w))

theorem uniform (hn : Near w U) (l t : ℕ) :
    ∃ s : Scale, ∀ f : Perm w.length, ∃ i,
      ∀ u : I, cproj w (permute f (entry w.length l t (s.square.symm u))) ∈ U i := by
  have hh (f : Perm w.length) := hn (permute f ∘ entry w.length l t)
    ⟨center l t ∘ f,speed l t ∘ f,fun _ => rfl⟩
  choose i N hN hn' using hh
  obtain ⟨s,hs⟩ := Scale.local_square (show (⋂ f, N f) ∈ 𝓝 (0:ℂ) from
    iInter_mem.mpr hN)
  exact ⟨s,fun f => ⟨i f,fun u => hn' f _ (mem_iInter.mp (hs (unitInterval.symm u)) f)⟩⟩

theorem occur (hn : Near w U) (a : colored w) (ha : a ∈ turns w) :
    ∃ (i : J) (y : Configuration w) (r : Path (base w) y) (p : Path y y),
      range p ⊆ U i ∧ artin w (around r p) = a := by
  obtain ⟨g,l,t,h₀,e⟩ := ha
  obtain ⟨s,h⟩ := uniform U hn l t
  obtain ⟨f,r,hf⟩ := prescribe w (s.square.symm.map (entry_cont w.length l t)) g
  obtain ⟨i,hi⟩ := h f
  refine ⟨i,_,r,((s.square.symm.map (entry_cont w.length l t)).map
    (permute f).continuous).map (ccont w),range_subset_iff.mpr hi,?_⟩
  apply Subtype.ext
  change (artin w _).val = a.val
  refine hf.trans ?_
  change g⁻¹ * ((atlas w.length).T (s.square.symm.map (image_cont w.length l t)))⁻¹ * g = a.val
  rw [← Path.map_symm,Charts.read_symm,inv_inv,trace s h₀,e]

/-- Based local loops in a chart image with conjugation for the choice of access path from
the common base point. -/
def LocalImages (D : LocalSystems.Charts (colored w))
    (V : D.I → Set (Configuration w)) : Prop :=
  ∀ (i : D.I) (y : Configuration w) (r : Path (base w) y) (p : Path y y),
    range p ⊆ V i → ∃ b g, g * D.loops i b * g⁻¹ = artin w (around r p)

theorem detects (D : LocalSystems.Charts (colored w)) (V : D.I → Set (Configuration w))
    (h : Near w V) (hs : LocalImages D V) : LocalSystems.Detects (turns w) D := by
  intro a ha
  obtain ⟨i,y,r,p,hp,e⟩ := occur V h a ha
  obtain ⟨b,g,hg⟩ := hs i y r p hp
  exact ⟨i,b,g,1,one_ne_zero,by rwa [pow_one,← e]⟩

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
