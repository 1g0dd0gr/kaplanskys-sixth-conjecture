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

public import LeanK6.Moduli.RootStacks.Atlases.Intrinsic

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

theorem line_congr {p q : C(ℝ,Labelled m r)} (e : p =ᶠ[𝓝 (0:ℝ)] q) {v : Directions m r}
    (h : Line hm q v) : Line hm p v := by
  obtain ⟨ξ,hξ,k,a⟩ := h
  refine ⟨ξ,hξ,k,?_⟩
  rw [e.self_of_nhds]
  filter_upwards [e,a] with t ht kt
  exact ht.trans kt

theorem line_unique {p : C(ℝ,Labelled m r)} {v w : Directions m r}
    (h : Line hm p v) (k : Line hm p w) : v = w := by
  obtain ⟨ξ,hξ,eξ,a⟩ := h
  obtain ⟨η,hη,eη,b⟩ := k
  have small (f : ℝ → (Ω).K.E) (d : ContinuousAt f 0) (e : f 0 = 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ Metric.ball 0 ((Ω).K.r (p 0)) :=
    d.eventually (Metric.isOpen_ball.mem_nhds (by rw [e]; exact Elliptic.ClosedHermitianForm.centre_mem _))
  refine hξ.unique (hη.congr_of_eventuallyEq ?_)
  filter_upwards [small ξ hξ.continuousAt eξ,small η hη.continuousAt eη,a,b] with t h k e d
  have : Subsingleton ((Ω).K.chart (p 0)).G := inferInstanceAs (Subsingleton Unit)
  exact (Ω).K.inj (p 0) h k (e.symm.trans d)

theorem local_lift (g : C(ℝ, RootCurve m r)) :
    ∃ f : C(ℝ, Room m r), Room.bases f =ᶠ[𝓝 (0:ℝ)] g := by
  obtain ⟨U,h,o,c,d⟩ := Room.point_lifts g.continuous 0
  obtain ⟨s,t⟩ := Room.restrict_curve o id continuous_id h
  refine ⟨c.comp s,?_⟩
  filter_upwards [t] with x hx
  exact (d (s x)).trans (congrArg g hx)

theorem chart_congr (f g : C(ℝ, Room m r)) (e : Room.bases f =ᶠ[𝓝 (0:ℝ)] Room.bases g)
    {v : Directions m r} (h : Line hm (Room.labels g) v) :
    ∃ w : Directions m r, Line hm (Room.labels f) w ∧
      identify (f 0) w = action (eqToHom (show (f 0).base = (g 0).base from e.self_of_nhds))
        (identify (g 0) v) := by
  obtain ⟨U,k,o,a⟩ := mem_nhds_iff.mp e
  obtain ⟨s,t⟩ := Room.restrict_curve o id continuous_id a
  let c : C(ℝ,ℝ) := ⟨fun x => (s x).val,continuous_subtypeVal.comp s.continuous⟩
  have eq (u : ℝ) : (f (c u)).base = (g (c u)).base := k (s u).property
  let d (u : ℝ) : (f (c u)).base ⟶ (g (c u)).base := eqToHom (eq u)
  have hd : Continuous fun u => (⟨_,_,d u⟩ : Arrows m r) := by
    refine arrows_continuous (Room.cont_base.comp (f.continuous.comp c.continuous))
      (Room.cont_base.comp (g.continuous.comp c.continuous)) d (fun i => ?_)
    refine (continuous_const (y:= (1:ℂ))).congr (fun u => ?_)
    exact (show ∀ (x y : RootCurve m r) (e : x = y), 1 = (eqToHom e).scale i by
      rintro _ _ rfl; rfl) _ _ (eq u)
  have t' (p : C(ℝ, Room m r)) : Room.labels (p.comp c) =ᶠ[𝓝 (0:ℝ)] Room.labels p :=
    t.mono (fun _ h => congrArg (fun y => (p y).label) h)
  obtain ⟨w,hw,l⟩ := velocity_change (f.comp c) (g.comp c) d hd (line_congr (t' g) h)
  refine ⟨w,line_congr (t' f).symm hw,?_⟩
  change identify (f (c 0)) w = action (eqToHom (eq 0)) (identify (g (c 0)) v) at l
  have h₀ : c 0 = 0 := t.self_of_nhds
  have b : ∃ u : (f (c 0)).base = (g (c 0)).base,
      identify (f (c 0)) w = action (eqToHom u) (identify (g (c 0)) v) := ⟨eq 0,l⟩
  rw [h₀] at b
  exact b.choose_spec

def Velocity (g : C(ℝ, RootCurve m r)) (v : Directions m r) : Prop :=
  ∃ f : C(ℝ, Room m r), ∃ e : (fun t => (f t).base) =ᶠ[𝓝 (0:ℝ)] g,
    ∃ w, Line hm (Room.labels f) w ∧ identify (f 0) w = action (eqToHom e.self_of_nhds) v

theorem velocity (f : C(ℝ, Room m r)) {w : Directions m r} (h : Line hm (Room.labels f) w) :
    Velocity (Room.bases f) (identify (f 0) w) :=
  ⟨f,EventuallyEq.rfl,w,h,(action_id _ _).symm⟩


theorem Velocity.chart {g : C(ℝ, RootCurve m r)} {v : Directions m r} (h : Velocity g v)
    (f : C(ℝ, Room m r)) (e : (fun t => (f t).base) =ᶠ[𝓝 (0:ℝ)] g) :
    ∃ w, Line hm (Room.labels f) w ∧ identify (f 0) w = action (eqToHom e.self_of_nhds) v := by
  obtain ⟨p,k,u,hu,he⟩ := h
  obtain ⟨w,a,b⟩ := chart_congr f p (e.trans k.symm) hu
  refine ⟨w,a,b.trans ?_⟩
  rw [he,← action_comp,eqToHom_trans]

theorem Velocity.unique {g : C(ℝ, RootCurve m r)} {v w : Directions m r} (h : Velocity g v)
    (k : Velocity g w) : v = w := by
  obtain ⟨f,e⟩ := local_lift g
  obtain ⟨u,hu,eu⟩ := h.chart f e
  obtain ⟨t,ht,et⟩ := k.chart f e
  exact (action _).injective (eu.symm.trans ((congrArg (identify (f 0))
    (line_unique hu ht)).trans et))

theorem velocities (b : RootCurve m r) (v : Directions m r) :
    ∃ g : C(ℝ, RootCurve m r), g 0 = b ∧ Velocity g v := by
  obtain ⟨x,rfl⟩ := Room.left.onto b
  obtain ⟨w,rfl⟩ := (identify x).surjective v
  obtain ⟨g,rfl,h,_⟩ := Room.velocities x w 0
  exact ⟨Room.bases g,rfl,velocity g h⟩

end LeanK6.Divisibility.RootSpace
end

