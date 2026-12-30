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

public import LeanK6.Rigidity.OrderedConfigurations.Cohomology
public import LeanK6.Rigidity.BoundaryForms.Boundary
public import LeanK6.Rigidity.BoundaryForms.Values
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchProjection
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrbBase
public import LeanK6.Moduli.Stacks.Orbifolds.ClassEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open Cochain CategoryTheory
open LeanK6.Divisibility.Orbifold LeanK6.Divisibility.RootForms LeanK6.Divisibility.Moduli
open LeanK6.Divisibility.RootComparison.Etale.Clutching

def complexAt (hm : 2 ≤ m) (r : ℕ) [NeZero r] :
    (@curves m r ⟨hm⟩ _).ComplexOrb ≌ (rootAtlas m r).Orb :=
  (@curves m r ⟨hm⟩ _).complexEquivalence.trans (@toRoots m r ⟨hm⟩ _)

def loopMap {A : Type*} {B : Type*} [Groupoid A] [Groupoid B] (e : A ≌ B) (x : A) :
    (x ⟶ x) ≃* (e.functor.obj x ⟶ e.functor.obj x) where
  __ := e.fullyFaithfulFunctor.homEquiv
  map_mul' a b := e.functor.map_comp a b

variable [NeZero r] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hm : 2 ≤ m) (ρ : Twisted m r →* Module.End ℂ V)

theorem read_loop (q : Labelled m r) (g : rootPoint q.proj ⟶ rootPoint q.proj)
    (v : (system hm ρ).fiber (rootPoint q.proj)) :
    read hm ρ q ((system hm ρ).monodromy _ g v) =
      (ρ.comp (root_loops hm q).toMonoidHom) g (read hm ρ q v) :=
  read_T hm ρ q q g v

theorem read_loop_class (q : Labelled m r) (a : (system hm ρ).H) :
    Canonical.mapH _ _ (read hm ρ q).toLinearMap (read_loop hm ρ q)
      ((system hm ρ).loopH (rootPoint q.proj) a) =
      Cochain.restrict ρ (root_loops hm q).toMonoidHom (pullClass hm ρ q a) := by
  obtain ⟨z,rfl⟩ := (system hm ρ).class_surjective a
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => ?_))
  exact congrArg (fun k => read hm ρ q (z.val _ _ k)) (root_model_inv hm q q g).symm

structure ChartAt (x : (rootAtlas m r).Orb) where
  q : Labelled m r
  over : rootPoint q.proj = x

def chartAt (x : (rootAtlas m r).Orb) : ChartAt x :=
  ⟨(labelled_surj (rootValue x)).choose, congrArg rootPoint (labelled_surj (rootValue x)).choose_spec⟩

namespace ChartAt

variable {x : (rootAtlas m r).Orb} (j : ChartAt x)

def loops : (x ⟶ x) ≃* Twisted m r :=
  j.over ▸ (root_loops hm j.q)

def frame : (system hm ρ).fiber x ≃ₗ[ℂ] V :=
  j.over ▸ read hm ρ j.q

theorem action (g : x ⟶ x) (v : (system hm ρ).fiber x) :
    j.frame hm ρ ((system hm ρ).monodromy x g v) =
      (ρ.comp (j.loops hm).toMonoidHom) g (j.frame hm ρ v) := by
  rcases j with ⟨q,rfl⟩
  exact read_loop hm ρ q g v

theorem pull (a : H1 ρ) :
    Canonical.mapH _ _ (j.frame hm ρ).toLinearMap (j.action hm ρ)
      ((system hm ρ).loopH x (descend hm ρ a)) =
      Cochain.restrict ρ (j.loops hm).toMonoidHom a := by
  rcases j with ⟨q,rfl⟩
  exact (read_loop_class hm ρ q (descend hm ρ a)).trans
    (congrArg (Cochain.restrict ρ (root_loops hm q).toMonoidHom) (pull_descend hm ρ q a))

end ChartAt

abbrev complexSpace (hm : 2 ≤ m) (r : ℕ) [NeZero r] :=
  (@curves m r ⟨hm⟩ _).ComplexOrb

variable (x : complexSpace hm r)

def stackLoops : (x ⟶ x) ≃* Twisted m r :=
  (loopMap (complexAt hm r) x).trans
    ((chartAt ((complexAt hm r).functor.obj x)).loops hm)

abbrev complexSystem := (system hm ρ).pull (complexAt hm r).functor

def stackFrame : (complexSystem hm ρ).fiber x ≃ₗ[ℂ] V :=
  (chartAt ((complexAt hm r).functor.obj x)).frame hm ρ

theorem stack_action (g : x ⟶ x) (v : (complexSystem hm ρ).fiber x) :
    stackFrame hm ρ x ((complexSystem hm ρ).monodromy x g v) =
      (ρ.comp (stackLoops hm x).toMonoidHom) g (stackFrame hm ρ x v) :=
  (chartAt ((complexAt hm r).functor.obj x)).action hm ρ ((complexAt hm r).functor.map g) v

theorem stack_pull (a : H1 ρ) :
    Canonical.mapH _ _ (stackFrame hm ρ x).toLinearMap (stack_action hm ρ x)
      ((complexSystem hm ρ).loopH x
        ((system hm ρ).pullH (complexAt hm r).functor (descend hm ρ a))) =
      Cochain.restrict ρ (stackLoops hm x).toMonoidHom a := by
  let F := complexAt hm r
  let j := chartAt (F.functor.obj x)
  have h := congrArg (Cochain.restrict (ρ.comp (j.loops hm).toMonoidHom)
    (loopMap F x).toMonoidHom) (j.pull hm ρ a)
  refine Eq.trans ?_ (h.trans ?_)
  · generalize descend hm ρ a = b
    obtain ⟨z,rfl⟩ := (system hm ρ).class_surjective b
    rfl
  · obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl

end LeanK6.Divisibility.Ordered
end

