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

public import LeanK6.Rigidity.BoundaryForms.System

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

open Cochain Moduli

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Twisted m r →* Module.End ℂ V)

def pullClass (p : Labelled m r) : (system hm ρ).H →ₗ[ℂ] H1 ρ :=
  (Point.restrict (reference ρ) (modelPoint p)).comp
    ((trivialization hm ρ).pushH.comp ((system hm ρ).pullH (rootModel hm)))

theorem pull_descend (p : Labelled m r) (a : H1 ρ) : pullClass hm ρ p (descend hm ρ a) = a := by
  exact (congrArg (Point.restrict (reference ρ) (modelPoint p)) (trivialize_class hm ρ a)).trans
    (Point.frame_restrict (N := labelled m r) ρ a _)

theorem pull_injective (p : Labelled m r) : Function.Injective (pullClass hm ρ p) := by
  intro c d h
  apply (rootResolution hm).injectiveH (system hm ρ)
  let f := (reference ρ).backward (Chart.change (rootResolution hm))
  have e (u : ((system hm ρ).pull (rootModel hm)).H) :
      f.pushH ((trivialization hm ρ).pushH u) = u := by
    obtain ⟨z,rfl⟩ := ((system hm ρ).pull (rootModel hm)).class_surjective u
    apply congrArg ((system hm ρ).pull (rootModel hm)).classOf
    exact Subtype.ext (funext fun x => funext fun y => funext fun a =>
      (reference ρ).backward_forward (Chart.change (rootResolution hm)) x (z.val x y a))
  have k : (trivialization hm ρ).pushH ((system hm ρ).pullH (rootModel hm) c) =
      (trivialization hm ρ).pushH ((system hm ρ).pullH (rootModel hm) d) :=
    Point.restrict_injective (reference ρ) (modelPoint p) h
  exact (e _).symm.trans ((congrArg f.pushH k).trans (e _))

def classEquiv (p : Labelled m r) : H1 ρ ≃ₗ[ℂ] (system hm ρ).H :=
  LinearEquiv.ofLinearMap (descend hm ρ) (pullClass hm ρ p)
    (LinearMap.ext fun _ => (pull_injective hm ρ p) (pull_descend hm ρ p _))
    (LinearMap.ext (pull_descend hm ρ p))

theorem pull_independent (p q : Labelled m r) : pullClass hm ρ p = pullClass hm ρ q := by
  apply LinearMap.ext
  intro c
  obtain ⟨a,rfl⟩ := (classEquiv hm ρ p).surjective c
  exact (pull_descend hm ρ p a).trans (pull_descend hm ρ q a).symm

def periods (ss : Semisimple ρ) (a : H1 ρ) : (system hm ρ).Z :=
  (rootCanonical hm).lift (system hm ρ) (semisimple hm ρ ss) (descend hm ρ a)

theorem periods_class (ss : Semisimple ρ) (a : H1 ρ) :
    (system hm ρ).classOf (periods hm ρ ss a) = descend hm ρ a :=
  (rootCanonical hm).represents _ _ _

theorem periods_zero (ss : Semisimple ρ) (a : H1 ρ) :
    periods hm ρ ss a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply (descend_zero hm ρ a).mp
    rw [← periods_class hm ρ ss,h,map_zero]
  · rintro rfl
    rw [periods,map_zero,map_zero]

theorem periods_model (ss : Semisimple ρ) (a : H1 ρ) :
    (trivialization hm ρ).pushZ ((system hm ρ).pullZ (rootModel hm) (periods hm ρ ss a)) =
      (labelCanonical hm).lift (reference ρ) (Point.frame_semisimple (N := labelled m r) ρ ss)
        (Point.frameH (N := labelled m r) ρ a) := by
  rw [periods,← (root_model_admissible hm).pull,← (labelCanonical hm).natural,trivialize_class]

theorem read_periods (ss : Semisimple ρ) (a : H1 ρ) (p q : Labelled m r)
    (u : rootPoint p.proj ⟶ rootPoint q.proj) :
    read hm ρ p ((periods hm ρ ss a).val _ _ u) =
      (stack r hm).form ρ a (root_paths hm p q u • q) p := by
  let g := root_paths hm p q u
  have h := congrArg (fun z => z.val _ _ (modelEdge p q g)) (periods_model hm ρ ss a)
  refine ((congrArg (fun b => read hm ρ p ((periods hm ρ ss a).val _ _ b))
    (root_model_inv hm p q u)).symm.trans h).trans ?_
  change Point.integral theory (stack r hm) (reference ρ)
    (Point.frameH (N := labelled m r) ρ a) (modelEdge p q g) = _
  exact congrArg (fun v => (stack r hm).form ρ v (g • q) p)
    (Point.frame_restrict (N := labelled m r) ρ a (modelPoint p))

theorem edge_periods (ss : Semisimple ρ) (a : H1 ρ) (p q : Labelled m r) :
    read hm ρ p ((periods hm ρ ss a).val _ _ ((root_paths hm p q).symm 1)) =
      (stack r hm).form ρ a q p := by
  rw [read_periods hm ρ ss a p q,Equiv.apply_symm_apply,one_smul]

theorem periods_jump (ss : Semisimple ρ) (a : H1 ρ) {x y : Stable m r}
    (g : Gauge m r) (e : rotate g y = x) : (periods hm ρ ss a).val _ _ (rootJump g e) = 0 :=
  root_integral_jump hm _ _ _ g e

theorem smooth_periods (ss : Semisimple ρ) (a : H1 ρ) {x y : Univ m} (g : Motion m)
    (γ : Path x (g.1.val • y)) :
    read hm ρ (Labelled.param r x) ((periods hm ρ ss a).val _ _ (smoothMotion r g γ)) =
      (stack r hm).form ρ a (g.1.val • Labelled.param r y) (Labelled.param r x) := by
  rw [read_periods hm ρ ss a (Labelled.param r x) (Labelled.param r y),smooth_motion_label,
    Labelled.motion_smul]


end LeanK6.Divisibility.RootForms
end
