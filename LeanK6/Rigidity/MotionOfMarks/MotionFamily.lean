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

public import LeanK6.Rigidity.MotionOfMarks.MotionProper

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

def onFiber {t : ℂ} (x : T.graph t) : T.totalGraph :=
  ⟨(t,x.val),x.property⟩

def UniformLimit (T : ExpansionData z) : Prop :=
  ∀ U : Set T.totalGraph, IsOpen U →
    (∀ (C : T.Component) (u : OnePoint ℂ), onFiber (T.centralComponent C u) ∈ U) →
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x : T.graph t, onFiber x ∈ U

theorem uniform_limit (gl : SphericalChart.StableWitness.Gluing T) : T.UniformLimit := by
  intro U op cover
  let p := fun x : T.totalGraph => x.val.1
  have closed : IsClosed (p '' Uᶜ) := T.family_proper.isClosedMap _ op.isClosed_compl
  have nz : 0 ∈ (p '' Uᶜ)ᶜ := by
    rintro ⟨⟨⟨t,x⟩,h⟩,hx,eq⟩
    change t = 0 at eq
    subst t
    change x ∈ T.graph 0 at h
    rw [gl.special] at h
    obtain ⟨C,u,rfl⟩ := Set.mem_iUnion.mp h
    exact hx (cover C u)
  filter_upwards [closed.isOpen_compl.mem_nhds nz] with t ht
  intro x
  by_contra e
  exact ht ⟨onFiber x,e,rfl⟩

structure StableSections (T : ExpansionData z) where
  radius : ℝ
  pos : 0 < radius
  within : radius ≤ T.radius
  marks : J → C(ball (0 : ℂ) radius,T.totalGraph)
  coords : ∀ i t, (marks i t).val =
    (t.val,fun C : T.Component => T.componentSection C.property i t.val)
  regular : ∀ t : ℂ, t ≠ 0 → Nonempty (OnePoint ℂ ≃ₜ T.graph t)
  uniform : T.UniformLimit

theorem stable_sections (gl : SphericalChart.StableWitness.Gluing T) :
    Nonempty (T.StableSections) := by
  obtain ⟨r,a,h,s,c⟩ := gl.section_disk
  exact ⟨⟨r,a,h,s,c,gl.generic,uniform_limit gl⟩⟩

namespace StableSections
variable (S : T.StableSections)

def origin : ball (0 : ℂ) S.radius := ⟨0,mem_ball_self S.pos⟩

theorem mark_on_graph (i : J) (t : ball (0 : ℂ) S.radius) :
    (fun C : T.Component => T.componentSection C.property i t.val) ∈ T.graph t.val := by
  have h := (S.marks i t).property
  rw [S.coords] at h
  exact h

def onGraph (i : J) (t : ball (0 : ℂ) S.radius) : T.graph t.val :=
  ⟨_,S.mark_on_graph i t⟩

def central (i : J) : T.graph 0 := S.onGraph i S.origin

theorem central_val (i : J) (C : T.Component) :
    (S.central i).val C =
      if i ∈ C.val then ↑(T.coeff i (T.splitDepth C.val)) else ∞ :=
  T.componentSection_central C.property i

theorem generic_val (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
    (i : J) (t : ball (0 : ℂ) S.radius) (nt : t.val ≠ 0) :
    (S.onGraph i t).val (T.rootComponent A) = ↑(z i t.val) :=
  T.root_section A t.val (ball_subset_ball S.within t.property) nt i

theorem injective (i j : J) (h : S.central i = S.central j) : i = j := by
  by_contra e
  obtain ⟨C,hC,_,_,n⟩ := T.componentSection_separates i j e
  exact n (congrArg (fun p : T.graph 0 => p.val ⟨C,hC⟩) h)
end StableSections

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
