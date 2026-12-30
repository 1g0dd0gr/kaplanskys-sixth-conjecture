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

public import LeanK6.Moduli.RootStacks.Atlases.Velocity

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
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

section

variable {A : Orbifold.Atlas} (E : LocalSystem A.Orb) (b : E.Z)

theorem germ_segment {x y s t : A.Obj} (p : Path x y) (q : Path s t) (e : x = s) (k : y = t)
    (h : ∀ r, p r = q r) :
    b.val _ _ (A.segment ⟦p⟧) = E.T (A.jump (eqToHom e)) (b.val _ _ (A.segment ⟦q⟧)) := by
  subst s t
  have l : p = q := Path.ext (funext h)
  rw [l,eqToHom_refl,A.jump_id,E.id]

theorem germ_primitive {f g : C(ℝ,A.Obj)} (e : f =ᶠ[𝓝 (0:ℝ)] g) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      Atlas.primitive (A:=A) E b (𝟭 _) f t =
        E.T (A.jump (eqToHom e.self_of_nhds)) (Atlas.primitive (A:=A) E b (𝟭 _) g t) := by
  obtain ⟨d,hd,k⟩ := Metric.mem_nhds_iff.mp e
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with t ht
  refine germ_segment E b (Atlas.radial (A:=A) f t) (Atlas.radial (A:=A) g t) _
    (show f t = g t from k ht) ?_
  intro u
  apply k
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg u.property.1]
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  exact (mul_le_of_le_one_left (abs_nonneg t) u.property.2).trans_lt ht

theorem germ_derivative {f g : C(ℝ,A.Obj)} (e : f =ᶠ[𝓝 (0:ℝ)] g)
    {v : E.fiber (A.vertex (g 0))}
    (h : HasValue (Atlas.primitive (A:=A) E b (𝟭 _) f) (E.T (A.jump (eqToHom e.self_of_nhds)) v)) :
    HasValue (Atlas.primitive (A:=A) E b (𝟭 _) g) v := by
  let p := A.jump (eqToHom e.self_of_nhds)
  intro ℓ
  have k := h (ℓ.comp (E.parallel p).toLinearMap)
  refine (k.congr_deriv ?_).congr_of_eventuallyEq ?_
  · exact congrArg ℓ (E.parallel_T p v)
  · filter_upwards [germ_primitive E b e] with t ht
    exact (congrArg ℓ ((congrArg (E.parallel p) ht).trans (E.parallel_T _ _))).symm

end

variable (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H)

def Computes (z : E.Z) (w : OneForm E) : Prop :=
  ∀ (g : C(ℝ, RootCurve m r)) (v : Directions m r), Velocity g v →
    HasValue (Atlas.primitive (A:=atlas m r) E z (𝟭 _) g) (w (g 0) v)

theorem computes : Computes E ((canonical m r).lift E ss c) (intrinsic E c) := by
  rintro g v ⟨f,e,u,hu,k⟩
  have h := intrinsic_derivative E ss c f u hu
  rw [k,invariant E ss c] at h
  exact germ_derivative E _ (f:=Room.bases f) (g:=g) e h

theorem computes_unique (w : OneForm E)
    (h : Computes E ((canonical m r).lift E ss c) w) : w = intrinsic E c :=
  derivative_unique E ss c w (fun p _ k => h _ _ (velocity p k))

theorem canonical_one_form :
    ∃! w : OneForm E, Invariant E w ∧ Computes E ((canonical m r).lift E ss c) w :=
  ⟨intrinsic E c,⟨invariant E ss c,computes E ss c⟩,fun w h => computes_unique E ss c w h.2⟩

end LeanK6.Divisibility.RootSpace
end

