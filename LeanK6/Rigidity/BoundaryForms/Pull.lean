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

public import LeanK6.Rigidity.BoundaryForms.Band

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace Slice

variable {m n l r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n} {hl : 2 ≤ l}
    {f : Twisted m r →* Twisted n r} {g : Twisted n r →* Twisted l r} (F : Slice hm hn f)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Twisted n r →* Module.End ℂ V)
    (σ : Twisted m r →* Module.End ℂ W) (j : V →ₗ[ℂ] W)
    (hj : ∀ g v, j (ρ (f g) v) = σ g (j v))


def straighten : (((system hn ρ).pull F.base).pull (rootModel hm)).Flat
    ((reference ρ).pull (Point.map F.chart)) :=
  Chart.transfer F.iso.hom (trivialization hn ρ)

theorem straighten_class (a : H1 ρ) :
    (F.straighten ρ).pushH (((system hn ρ).pull F.base).pullH (rootModel hm)
      ((system hn ρ).pullH F.base (descend hn ρ a))) =
    (reference ρ).pullH (Point.map F.chart) (Point.frameH (N := labelled n r) ρ a) := by
  exact (Chart.transferClass F.iso.hom (trivialization hn ρ) (descend hn ρ a)).trans
    (congrArg ((reference ρ).pullH (Point.map F.chart)) (trivialize_class hn ρ a))

def linear : ((reference ρ).pull (Point.map F.chart)).Flat (reference σ) where
  app _ := j
  natural u := hj (Point.label u)

theorem linear_class (a : H1 ρ) :
    (F.linear ρ σ j hj).pushH ((reference ρ).pullH (Point.map F.chart)
      (Point.frameH (N := labelled n r) ρ a)) =
    Point.frameH (N := labelled m r) σ
      (Canonical.mapH (ρ.comp f) σ j hj (Cochain.restrict ρ f a)) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

def chartMap : (((system hn ρ).pull F.base).pull (rootModel hm)).Flat
    ((system hm σ).pull (rootModel hm)) :=
  Chart.compose (Chart.compose (F.straighten ρ) (F.linear ρ σ j hj))
    ((reference σ).backward (Chart.change (rootResolution hm)))

theorem chart_class (a : H1 ρ) :
    (F.chartMap ρ σ j hj).pushH (((system hn ρ).pull F.base).pullH (rootModel hm)
      ((system hn ρ).pullH F.base (descend hn ρ a))) =
    (system hm σ).pullH (rootModel hm) (descend hm σ
      (Canonical.mapH (ρ.comp f) σ j hj (Cochain.restrict ρ f a))) := by
  let b := Canonical.mapH (ρ.comp f) σ j hj (Cochain.restrict ρ f a)
  unfold chartMap
  rw [Chart.composeH,Chart.composeH,F.straighten_class,F.linear_class,← trivialize_class hm σ b]
  exact Chart.cancel (reference σ) (Chart.change (rootResolution hm)) _

def identify : ((system hn ρ).pull F.base).Flat (system hm σ) :=
  Chart.descendMap (rootResolution hm) (F.chartMap ρ σ j hj)

theorem identify_class (a : H1 ρ) :
    (F.identify ρ σ j hj).pushH ((system hn ρ).pullH F.base (descend hn ρ a)) =
    descend hm σ (Canonical.mapH (ρ.comp f) σ j hj (Cochain.restrict ρ f a)) :=
  Chart.descend_class (rootResolution hm) _ _ _ (F.chart_class ρ σ j hj a)

theorem read_identify (p : Labelled m r) (v : (system hn ρ).fiber (F.base.obj (rootPoint p.proj))) :
    read hm σ p ((F.identify ρ σ j hj).app _ v) =
      j (read hn ρ (F.lift p) ((system hn ρ).parallel (F.compare p) v)) := by
  refine (congrArg (read hm σ p)
    (Chart.descend_app (rootResolution hm) (F.chartMap ρ σ j hj) (modelPoint p) v)).trans ?_
  exact (reference σ).forward_backward (Chart.change (rootResolution hm)) (modelPoint p)
    (j (read hn ρ (F.lift p) ((system hn ρ).parallel (F.compare p) v)))

theorem bijective (h : Function.Bijective j) (x : (rootAtlas m r).Orb) :
    Function.Bijective ((F.identify ρ σ j hj).app x) := by
  obtain ⟨p,hp⟩ := labelled_surj (rootValue x)
  have ex : rootPoint p.proj = x := congrArg rootPoint hp
  subst x
  let L := (system hn ρ).parallel (F.compare p)
  have e : (fun v => read hm σ p ((F.identify ρ σ j hj).app _ v)) =
      j ∘ read hn ρ (F.lift p) ∘ L := funext (F.read_identify ρ σ j hj p)
  have H : Function.Bijective ((read hm σ p) ∘ (F.identify ρ σ j hj).app _) := by
    rw [show (read hm σ p) ∘ (F.identify ρ σ j hj).app _ = _ from e]
    exact h.comp ((read hn ρ _).bijective.comp L.bijective)
  exact (Function.Bijective.of_comp_iff' (read hm σ p).bijective _).mp H

end Slice


end LeanK6.Divisibility.RootForms
end
