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

public import LeanK6.Rigidity.BoundaryForms.Direction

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


variable (ss : Semisimple ρ) (tt : Semisimple σ)
    (a : H1 ρ) (b : H1 σ)
    (e : b = Canonical.mapH (ρ.comp f) σ j hj (Cochain.restrict ρ f a))

include e in
theorem identify_periods :
    periods hm σ tt b =
      (F.identify ρ σ j hj).pushZ ((system hn ρ).pullZ F.base (periods hn ρ ss a)) := by
  unfold periods
  rw [e,← F.identify_class ρ σ j hj,← F.admissible.pull,(rootCanonical hm).natural]

include e in
theorem identify_path {x y : (rootAtlas m r).Orb} (v : x ⟶ y) :
    (periods hm σ tt b).val _ _ v =
    (F.identify ρ σ j hj).app x ((periods hn ρ ss a).val _ _ (F.base.map v)) :=
  congrArg (fun z => z.val x y v) (F.identify_periods ρ σ j hj ss tt a b e)

include e ss tt

theorem identify_field (p : Labelled m r) (v : (stack r hm).K.E) :
    field hm σ b p v =
    (F.identify ρ σ j hj).app _ (atLift hm ((system hn ρ).pull F.base)
      ((system hn ρ).pullH F.base (descend hn ρ a)) p v) := by
  unfold field
  rw [e,← F.identify_class ρ σ j hj]
  exact atLift_push hm _ (F.admissible.semisimple _ (semisimple hn ρ ss))
    (semisimple hm σ tt) _ p v

theorem identify_direction (p : Labelled m r) (v : (stack r hm).K.E) :
    read hm σ p (field hm σ b p v) =
      j (read hn ρ (F.lift p) (field hn ρ a (F.lift p) (F.direction p v))) := by
  rw [F.identify_field ρ σ j hj ss tt a b e,F.read_identify,
    ← F.derivative_compare _ (semisimple hn ρ ss)]

theorem identify_differential (p : Labelled m r) (v : (stack r hm).K.E) :
    BoundaryRigidity.Tangent.differential (stack r hm) ((stack r hm).form σ b) p v =
      j (BoundaryRigidity.Tangent.differential (stack r hn) ((stack r hn).form ρ a)
        (F.lift p) (F.direction p v)) := by
  rw [← read_field hm σ tt b p v, F.identify_direction ρ σ j hj ss tt a b e,read_field hn ρ ss]

end Slice


end LeanK6.Divisibility.RootForms
end
