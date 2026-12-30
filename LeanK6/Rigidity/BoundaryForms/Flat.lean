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

public import LeanK6.Rigidity.BoundaryForms.Field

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

    (σ : Twisted m r →* Module.End ℂ W)
    (j : V →ₗ[ℂ] W)
    (hj : ∀ g v, j (ρ g v) = σ g (j v))

def flat : (system hm ρ).Flat (system hm σ) where
  app _ := j
  natural {_ _} u := hj (Point.label ((rootResolution hm).sectionMap.map u))

theorem read_flat (p : Labelled m r) (v : (system hm ρ).fiber (rootPoint p.proj)) :
    read hm σ p ((flat hm ρ σ j hj).app _ v) = j (read hm ρ p v) :=
  (hj (Point.label (Groupoid.inv ((rootResolution hm).liftIdentity (modelPoint p)))) v).symm

theorem split_class (k : W →ₗ[ℂ] V) (hk : ∀ g v, k (σ g v) = ρ g (k v))
    (e : ∀ v, k (j v) = v) (b : (system hm ρ).H) :
    (flat hm σ ρ k hk).pushH ((flat hm ρ σ j hj).pushH b) = b := by
  obtain ⟨z,rfl⟩ := (system hm ρ).class_surjective b
  apply congrArg (system hm ρ).classOf
  exact Subtype.ext (funext fun x => funext fun y => funext fun u => e (z.val x y u))

theorem injective_periods (inj : Function.Injective j) :
    Function.Injective (flat hm ρ σ j hj).pushZ := by
  intro b c h
  refine Subtype.ext (funext fun x => funext fun y => funext fun u => inj ?_)
  exact congrArg (fun z => z.val x y u) h

variable (ss : Semisimple ρ) (tt : Semisimple σ) (a : H1 ρ) (b : H1 σ)

theorem period_equivalence :
    periods hm σ tt b = (flat hm ρ σ j hj).pushZ (periods hm ρ ss a) ↔
      ∀ p q, (stack r hm).form σ b p q = j ((stack r hm).form ρ a p q) := by
  constructor
  · intro h p q
    rw [← edge_periods hm σ tt b q p, h,← edge_periods hm ρ ss a q p]
    exact read_flat hm ρ σ j hj q _
  · intro h
    refine Subtype.ext (funext fun x => funext fun y => funext fun u => ?_)
    obtain ⟨p,hp⟩ := labelled_surj (rootValue x)
    obtain ⟨q,hq⟩ := labelled_surj (rootValue y)
    have ex : rootPoint p.proj = x := congrArg rootPoint hp
    have ey : rootPoint q.proj = y := congrArg rootPoint hq
    subst x y
    apply (read hm σ p).injective
    change read hm σ p ((periods hm σ tt b).val _ _ u) =
      read hm σ p ((flat hm ρ σ j hj).app _ ((periods hm ρ ss a).val _ _ u))
    rw [read_flat,read_periods hm ρ ss a p q,read_periods hm σ tt b p q,h]

theorem class_equivalence :
    descend hm σ b = (flat hm ρ σ j hj).pushH (descend hm ρ a) ↔
      periods hm σ tt b = (flat hm ρ σ j hj).pushZ (periods hm ρ ss a) := by
  constructor
  · intro h
    unfold periods
    rw [h,(rootCanonical hm).natural]
  · intro h
    rw [← periods_class hm σ tt,← periods_class hm ρ ss,h]
    rfl

include ss tt in
theorem field_map (h : descend hm σ b = (flat hm ρ σ j hj).pushH (descend hm ρ a))
    (p : Labelled m r) (v : (stack r hm).K.E) :
    field hm σ b p v = (flat hm ρ σ j hj).app _ (field hm ρ a p v) := by
  unfold field
  rw [h]
  exact atLift_push hm _ (semisimple hm ρ ss) (semisimple hm σ tt) _ p v

include ss tt in
theorem differential_map (h : descend hm σ b = (flat hm ρ σ j hj).pushH (descend hm ρ a))
    (p : Labelled m r) (v : (stack r hm).K.E) :
    Tangent.differential (stack r hm) ((stack r hm).form σ b) p v =
      j (Tangent.differential (stack r hm) ((stack r hm).form ρ a) p v) := by
  rw [← read_field hm σ tt b p v,field_map hm ρ σ j hj ss tt a b h,read_flat,
    read_field hm ρ ss a p v]


end LeanK6.Divisibility.RootForms
end
