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

public import LeanK6.Moduli.Stacks.Uniformization.Zero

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

def coefficientMap {E L : LocalSystem A.Orb} (t : E.Flat L) (w : D.Section E) : D.Section L :=
  ⟨D.push t w.val,D.push_invariant t w.property⟩

variable (E : LocalSystem B.Orb) {F G : A.Orb ⥤ B.Orb}

def along (α : F ⟶ G) : D.Section (E.pull F) ≃ D.Section (E.pull G) where
  toFun := D.coefficientMap (E.forward α)
  invFun := D.coefficientMap (E.backward α)
  left_inv w := by
    apply Subtype.ext
    funext x
    exact LinearMap.ext (fun v => E.backward_forward α x (w.val x v))
  right_inv w := by
    apply Subtype.ext
    funext x
    exact LinearMap.ext (fun v => E.forward_backward α x (w.val x v))

variable (K : Normal B) (s : E.Semisimple) (a : E.H)

def restrictionTo {F : A.Map B} (h : D.Hol K F) : D.Section (E.pull F.induced) :=
  ⟨h.pull E (K.omega E s a),D.pull_invariant h E s a⟩

theorem canonical_restriction {F : A.Map B} (h : D.Hol K F) :
    D.restrictionTo E K s a h =
      D.harmonic (E.pull F.induced) (h.analytic.admissible.semisimple E s) (E.pullH F.induced a) :=
  Subtype.ext (h.canonical_form E s a)

variable (M : Atlas.Family A C B) {d d' e : C.Orb} (γ : d ⟶ d')

def parallel :
    D.Section (E.pull (M.horizontal d)) ≃ D.Section (E.pull (M.horizontal d')) :=
  D.along E (M.tracks γ)

theorem parallel_comp (δ : d' ⟶ e) (w : D.Section (E.pull (M.horizontal d))) :
    D.parallel E M (γ ≫ δ) w = D.parallel E M δ (D.parallel E M γ w) := by
  apply Subtype.ext
  funext x
  refine LinearMap.ext (fun v => ?_)
  change E.parallel ((M.vertical x).map (γ ≫ δ)) (w.val x v) =
    E.parallel ((M.vertical x).map δ) (E.parallel ((M.vertical x).map γ) (w.val x v))
  rw [Functor.map_comp,E.parallel_comp]

theorem equation_4_1 (f : D.Hol K (M.left (C.point d))) (g : D.Hol K (M.left (C.point d'))) :
    D.restrictionTo E K s a g = D.parallel E M γ (D.restrictionTo E K s a f) :=
  Subtype.ext (D.lemma_4_1 K E s a M γ f g)

end Normal

end LeanK6.Divisibility.Uniformization
end

