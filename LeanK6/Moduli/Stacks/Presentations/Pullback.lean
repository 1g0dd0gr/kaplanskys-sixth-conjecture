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

public import LeanK6.Moduli.Stacks.Presentations.Evaluation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000
open Orbifold.Coproduct

variable (X : MetricPresentation)

abbrev Form (E : LocalSystem X.Orb) := ∀ i, (X.normal i).OneForm (E.pull (X.includePart i))

def underlying {E : LocalSystem X.Orb} (w : X.Section E) : X.Form E :=
  fun i => (w i).val

theorem underlying_injective {E : LocalSystem X.Orb} :
    Function.Injective (X.underlying (E:=E)) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

def transport {E L : LocalSystem X.Orb} (t : E.Flat L) (w : X.Form E) : X.Form L :=
  fun i => (X.normal i).push (t.restrict (X.includePart i)) (w i)

def IsCanonical (E : LocalSystem X.Orb) (ss : E.Semisimple) (w : X.Section E) : Prop :=
  ∃ a : E.H, w = X.harmonic E ss a

def component (x : X.Orb) := (Coproduct.split X.charts).obj x

namespace Map

variable {A D Z : MetricPresentation} (f : Map A D Z)
    (E : LocalSystem Z.Orb) (ss : E.Semisimple) (a : E.H)

def branch (d : D.Orb) (i : A.I) (x : (A.charts i).Orb) :
    f.Branch i (D.component d).1 (D.component d).2 x :=
  (f.has_branch _ _ _ _).some

def pullback (d : D.Orb) (w : Z.Section E) : A.Form (E.pull (f.fiber d)) :=
  fun i x =>
    let b := f.branch d i x
    let m := f.target i (D.component d).1
    let Y := Z.includePart m
    letI := Module.restrictScalars ℝ ℂ (E.fiber (Y.obj b.point))
    letI := Module.restrictScalars ℝ ℂ (E.fiber (Y.obj (((f.parts i (D.component d).1).obj
      (D.component d).2).obj x)))
    letI := IsScalarTower.restrictScalars ℝ ℂ (E.fiber (Y.obj b.point))
    letI := IsScalarTower.restrictScalars ℝ ℂ (E.fiber (Y.obj (((f.parts i (D.component d).1).obj
      (D.component d).2).obj x)))
    ((E.T (Y.map b.arrow)).restrictScalars ℝ).comp
      (((w m).val b.point).comp (b.tangent.restrictScalars ℝ).toLinearMap)

theorem pullback_harmonic (d : D.Orb) :
    f.pullback E d (Z.harmonic E ss a) = A.underlying (f.pullForm E ss a d) := by
  funext i x
  exact LinearMap.ext fun v =>
    (f.formula E ss a i (D.component d).1 (D.component d).2 x (f.branch d i x) v).symm

end Map

variable {A D Z : MetricPresentation} (f : Map A D Z)
    (E : LocalSystem Z.Orb) (ss : E.Semisimple) (η : Z.Section E)
    (h : Z.IsCanonical E ss η) {d d' : D.Orb} (γ : d ⟶ d')

include h

theorem formula_4_1 :
    f.pullback E d' η = A.transport (f.parallel E γ) (f.pullback E d η) := by
  obtain ⟨a,rfl⟩ := h
  rw [f.pullback_harmonic,f.pullback_harmonic,lemma_4_1 f E ss a γ]
  rfl

theorem evaluate (i : A.I) (x : (A.charts i).Orb) (v : (A.part i).V) :
    f.pullback E d' η i x v =
      E.parallel ((f.family.map γ).app ((A.includePart i).obj x)) (f.pullback E d η i x v) := by
  rw [formula_4_1 f E ss η h γ]
  rfl

theorem invariant (d : D.Orb) :
    ∃! w : A.Section (E.pull (f.fiber d)), A.underlying w = f.pullback E d η := by
  obtain ⟨a,rfl⟩ := h
  rw [f.pullback_harmonic]
  exact ⟨_,rfl,fun _ hw => A.underlying_injective hw⟩

end LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
end
