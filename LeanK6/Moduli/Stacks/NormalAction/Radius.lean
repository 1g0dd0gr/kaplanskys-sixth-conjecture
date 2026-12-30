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

public import LeanK6.Moduli.Stacks.NormalAction.Turns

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


namespace Manifold
variable (X : Manifold)

def linear (p : X.M.space) (g : X.M.group) (h : g • p = p) : X.turns p :=
  ⟨(X.rotates p g h).choose,g,(X.rotates p g h).choose_spec⟩

def plane (p : X.M.space) : C(X.E,X.M.space) :=
  (continuous_germ (ball_mem_nhds _ (X.K.pos p)) (X.K.cont p)).choose

theorem germ (p : X.M.space) : (X.plane p : X.E → X.M.space) =ᶠ[𝓝 0] X.K.c p :=
  (continuous_germ (ball_mem_nhds _ (X.K.pos p)) (X.K.cont p)).choose_spec

theorem centre (p : X.M.space) : X.plane p 0 = p :=
  (X.germ p).self_of_nhds.trans (X.K.centre _)

theorem fixed_near (p : X.M.space) :
    ∀ᶠ z : X.E × X.E in 𝓝 (0,0), ∀ g : X.M.group,
      g • X.plane p z.2 = X.plane p z.1 → g • p = p := by
  have k : Tendsto (X.plane p) (𝓝 0) (𝓝 p) := by
    simpa only [X.centre] using (X.plane p).continuous.tendsto 0
  exact (k.prodMap_nhds k).eventually (X.nearby p p)

theorem linear_near (p : X.M.space) :
    ∀ᶠ z in 𝓝 (0:X.E), ∀ g : X.M.group, ∀ h : g • p = p,
      g • X.K.c p z = X.K.c p ((X.linear p g h).val z) := by
  have := (X.finite p).to_subtype
  have m : ∀ᶠ z in 𝓝 (0:X.E), ∀ g : {g : X.M.group | g • p = p},
      g.val • X.K.c p z = X.K.c p ((X.linear p g.val g.property).val z) :=
    eventually_all.mpr (fun g => (X.rotates p g.val g.property).choose_spec)
  exact m.mono (fun _ hz g h => hz ⟨g,h⟩)

structure Radius (p : X.M.space) where
  r : ℝ
  pos : 0 < r
  le : r ≤ X.K.r p
  eq : ∀ z ∈ ball (0 : X.E) r, X.plane p z = X.K.c p z
  fixed : ∀ u ∈ ball (0 : X.E) r, ∀ v ∈ ball (0 : X.E) r, ∀ g : X.M.group,
    g • X.plane p v = X.plane p u → g • p = p
  turns : ∀ z ∈ ball (0 : X.E) r, ∀ g : X.M.group, ∀ h : g • p = p,
    g • X.K.c p z = X.K.c p ((X.linear p g h).val z)

theorem exists_radius (p : X.M.space) : Nonempty (X.Radius p) := by
  obtain ⟨U,m,V,n,k⟩ := mem_nhds_prod_iff.mp (X.fixed_near p)
  have e := (X.germ p).and (X.linear_near p)
  obtain ⟨r,h,t⟩ := Metric.mem_nhds_iff.mp (inter_mem m (inter_mem n e))
  let δ := min r (X.K.r p)
  have a : ball (0 : X.E) δ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  exact ⟨⟨δ,lt_min h (X.K.pos _),min_le_right _ _,fun z hz => (t (a hz)).2.2.1,
    fun u hu v hv => k (show (u,v) ∈ U ×ˢ V from ⟨(t (a hu)).1,(t (a hv)).2.1⟩),
    fun z hz => (t (a hz)).2.2.2⟩⟩

def size (p : X.M.space) := (X.exists_radius p).some

end Manifold

end LeanK6.Divisibility.NormalAction
end

