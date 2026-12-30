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

public import LeanK6.Moduli.Stacks.Uniformization.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

variable (E : LocalSystem A.Orb)

def Invariant (η : D.OneForm E) : Prop :=
  ∀ {x y : A.Orb} (a : A.point x ⟶ A.point y) (r : D.Frame (x:=x) (y:=y) a) (v : D.E),
    η x (r.tangent v) = E.T (A.jump a) (η y v)

theorem compatible (b : E.Z) (n : Normalized E b) (h : D.RegularForm E b) :
    D.Invariant E (D.differential E b) := by
  intro x y a r v
  have eq : ∀ᶠ z in 𝓝 0, D.potential E b x (r.φ z) = E.T (A.jump a) (D.potential E b y z) := by
    filter_upwards [r.near] with z m
    have c := congrArg (b.val _ _) (r.moves m)
    erw [b.property _ _ _ (D.leg x (r.φ z)) (A.jump (r.arrows.app z m)),
      b.property _ _ _ (A.jump a) (D.leg y z),n (r.arrows.app z m),n a,
      map_zero (E.T _),add_zero,zero_add] at c
    exact c
  have p := ((h x).pre r.centred r.differentiable.differentiableAt).2 v
  rw [r.differentiable.fderiv] at p
  exact p.symm.trans (((h y).map (E.T (A.jump a)) (g := D.potential E b x ∘ r.φ) eq).2 v)

theorem invariant (s : E.Semisimple) (a : E.H) :
    D.Invariant E (D.omega E s a) :=
  D.compatible E _ (D.normalized E s a) (D.regular_leg E s a)

theorem pull_invariant {K : Normal B} {F : A.Map B} (h : D.Hol K F)
    (L : LocalSystem B.Orb) (s : L.Semisimple) (a : L.H) :
    D.Invariant (L.pull F.induced) (h.pull L (K.omega L s a)) := by
  rw [h.canonical_form]
  exact D.invariant _ _ _

theorem push_invariant {E L : LocalSystem A.Orb} (f : E.Flat L) {η : D.OneForm E}
    (h : D.Invariant E η) : D.Invariant L (D.push f η) := by
  intro x y a r v
  exact (congrArg (f.app x) (h a r v)).trans (f.natural (A.jump a) _)

abbrev Section (E : LocalSystem A.Orb) := {η : D.OneForm E // D.Invariant E η}

def harmonic (s : E.Semisimple) (a : E.H) : D.Section E :=
  ⟨D.omega E s a,D.invariant E s a⟩

end Normal

end LeanK6.Divisibility.Uniformization
end

