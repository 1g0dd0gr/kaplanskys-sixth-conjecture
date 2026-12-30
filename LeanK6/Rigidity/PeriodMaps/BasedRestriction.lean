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

public import LeanK6.Rigidity.PeriodMaps.Canonical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 820000

/-!
§§4.1–4.2. Restriction of the original cocycle in specified coordinates. A based path
intertwining the two maps of fundamental groups gives the prism identity with its
affine translation.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module Cochain

variable {k E G : Type*} [Field k] [AddCommGroup E] [Module k E] [Group G]
  (u : Period k G E)

structure BasedRestriction (H : Type*) [Group H] (D : Type*) [AddCommGroup D] [Module k D] where
  f : H →* G
  T : H →* Module.End k D
  fiber : E →ₗ[k] D
  flat : ∀ h x, fiber (u.T (f h) x) = T h (fiber x)

variable {u} {H L D F : Type*} [Group H] [Group L]
  [AddCommGroup D] [Module k D] [AddCommGroup F] [Module k F]
  (a : BasedRestriction u H D) (b : BasedRestriction u L F)

def BasedRestriction.period : Period k H D where
  T := a.T
  b h := a.fiber (u.b (a.f h))
  cross g h := by rw [map_mul, u.cross, map_add, a.flat]

theorem BasedRestriction.pull_class :
    cls a.period = mapH (u.T.comp a.f) a.T a.fiber a.flat (restrict u.T a.f (cls u)) := rfl

/-- The based path is in the group of the original sphere. Endpoint
permutations are included in this group. -/
structure Comparison (π : H →* L) (v : F →ₗ[k] D) where
  path : G
  loops : ∀ h, a.f h * path = path * b.f (π h)
  parallel : ∀ x, a.fiber (u.T path x) = v (b.fiber x)

variable {a b} {π : H →* L} {v : F →ₗ[k] D}

theorem Comparison.intertwines (c : Comparison a b π v)
    (hb : Function.Surjective b.fiber) :
    ∀ h z, v (b.T (π h) z) = a.T h (v z) := by
  intro h z
  obtain ⟨x, rfl⟩ := hb z
  rw [← b.flat, ← c.parallel, ← c.parallel, ← a.flat,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, c.loops]

theorem Comparison.prism (c : Comparison a b π v) :
    ∀ h, a.period.b h = v (b.period.b (π h)) +
      (a.fiber (u.b c.path) - a.T h (a.fiber (u.b c.path))) := by
  intro h
  have eq := congrArg (fun g => a.fiber (u.b g)) (c.loops h)
  change a.fiber (u.b (a.f h * c.path)) = a.fiber (u.b (c.path * b.f (π h))) at eq
  rw [u.cross, u.cross, map_add, map_add, a.flat, c.parallel] at eq
  change a.fiber (u.b (a.f h)) = v (b.fiber (u.b (b.f (π h)))) + _
  rw [← add_sub_assoc, add_comm (v _), ← eq, add_sub_cancel_right]

theorem Comparison.identifies (c : Comparison a b π v) (hb : Function.Surjective b.fiber) :
    mapH (b.T.comp π) a.T v (c.intertwines hb) (restrict b.T π (cls b.period)) =
      cls a.period :=
  prism_linear (b.period.pull π) a.period v (c.intertwines hb) (a.fiber (u.b c.path)) c.prism

end LeanK6.PeriodMaps.Canonical
