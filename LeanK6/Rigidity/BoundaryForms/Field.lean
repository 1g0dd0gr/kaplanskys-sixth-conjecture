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

public import LeanK6.Rigidity.BoundaryForms.Tangent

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
open Cochain Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open ClosedHermitianForm (coords)
open BoundaryRigidity


variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Twisted m r →* Module.End ℂ V)


abbrev field (a : H1 ρ) := atLift hm (system hm ρ) (descend hm ρ a)

theorem field_zero_iff (ss : Semisimple ρ) (a : H1 ρ) :
    (∀ p v, field hm ρ a p v = 0) ↔ a = 0 :=
  (atLift_zero_iff hm (system hm ρ) (semisimple hm ρ ss) (descend hm ρ a)).trans
    (descend_zero hm ρ a)

theorem read_lifted (ss : Semisimple ρ) (a : H1 ρ) (p q : Labelled m r) :
    read hm ρ p (lifted hm (system hm ρ) (descend hm ρ a) p q p) = (stack r hm).form ρ a q p := by
  rw [← edge hm (system hm ρ) (semisimple hm ρ ss)]
  exact edge_periods hm ρ ss a p q

theorem read_field (ss : Semisimple ρ) (a : H1 ρ) (p : Labelled m r) (v : (stack r hm).K.E) :
    read hm ρ p (field hm ρ a p v) =
      Tangent.differential (stack r hm) ((stack r hm).form ρ a) p v := by
  obtain ⟨γ,rfl,hγ⟩ := exists_line hm p v
  have d := derivative hm (system hm ρ) (semisimple hm ρ ss) (descend hm ρ a) hγ
  obtain ⟨ξ,hξ,h0,he⟩ := hγ
  let f := fun t => (stack r hm).form ρ a (γ t) (γ 0)
  have h (t : ℝ) : f t = read hm ρ (γ 0)
      (Atlas.primitive (A := rootAtlas m r) (system hm ρ) (periods hm ρ ss a) (𝟭 _) (project γ) t) := by
    unfold periods
    rw [on_curve,read_lifted hm ρ ss]
  apply (d.map (read hm ρ (γ 0)).toLinearMap h).unique
  apply directional (stack r hm) (Tangent.regular _ ρ ss a) (γ 0) hξ h0
  filter_upwards [he] with t ht
  exact congrArg (fun q => (stack r hm).form ρ a q (γ 0)) ht

theorem class_zero_at_lifts (ss : Semisimple ρ) (a : H1 ρ) :
    descend hm ρ a = 0 ↔
      ∀ p v, Tangent.differential (stack r hm) ((stack r hm).form ρ a) p v = 0 := by
  rw [descend_zero,← field_zero_iff hm ρ ss]
  refine forall_congr' (fun p => forall_congr' (fun v => ?_))
  rw [← read_field hm ρ ss a p v, map_eq_zero_iff _ (read hm ρ p).injective]

theorem atLift_push {E L : LocalSystem (rootAtlas m r).Orb} (P : E.Flat L) (ss : E.Semisimple)
    (tt : L.Semisimple) (c : E.H) (p : Labelled m r) (v : (stack r hm).K.E) :
    atLift hm L (P.pushH c) p v = P.app (rootPoint p.proj) (atLift hm E c p v) := by
  obtain ⟨γ,rfl,hγ⟩ := exists_line hm p v
  exact (derivative hm L tt (P.pushH c) hγ).unique
    ((derivative hm E ss c hγ).map (P.app (rootPoint (γ 0).proj)) (fun t => by
      rw [(rootCanonical hm).natural]
      rfl))


end LeanK6.Divisibility.RootForms
end
