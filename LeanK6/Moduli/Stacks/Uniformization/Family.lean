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

public import LeanK6.Moduli.Stacks.Uniformization.Canonical
public import LeanK6.Moduli.Stacks.Orbifolds.Family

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

variable (K : Normal B)
    (M : Atlas.Family A C B) (E : LocalSystem B.Orb) (ss : E.Semisimple) (a : E.H)
    {d d' : C.Orb} (γ : d ⟶ d')

def mapForm (F : A.Orb ⥤ B.Orb) (x : A.Obj) (z : D.E) :
    RealMap D.E (E.fiber (F.obj (A.vertex (D.c x z)))) :=
  ((chart (A:=A) (D.c x)).map F).form E ((K.canonical).lift E ss a) z

theorem by_charts (h : D.ByCharts K (M.left (C.point d)))
    (h' : D.ByCharts K (M.left (C.point d'))) (x : A.Obj) {z : D.E}
    (m : z ∈ ball 0 (D.r x)) (v : D.E) :
    D.mapForm K E ss a (M.horizontal d') x z v =
      E.parallel ((M.vertical (A.vertex (D.c x z))).map γ)
        (D.mapForm K E ss a (M.horizontal d) x z v) :=
  transport h.analytic h'.analytic (M.tracks γ) E ss a x m v

theorem lemma_4_1_chart (h : D.Hol K (M.left (C.point d))) (h' : D.Hol K (M.left (C.point d')))
    (x : A.Obj) {z : D.E} (m : z ∈ ball 0 (D.r x)) (v : D.E) :
    D.mapForm K E ss a (M.horizontal d') x z v =
      E.parallel ((M.vertical (A.vertex (D.c x z))).map γ)
        (D.mapForm K E ss a (M.horizontal d) x z v) :=
  D.by_charts K M E ss a γ h.charts h'.charts x m v

theorem pullback (F : A.Map B) (x : A.Obj) (z : D.E) {y : B.Obj}
    (f : Change B (F.onPoints.comp (D.c x)) (K.c y) z)
    (n : f.φ z ∈ ball 0 (K.r y)) (v : D.E) :
    D.mapForm K E ss a F.induced x z v =
    E.T (B.jump f.base)
      ((chart (A:=B) (K.c y)).form E ((K.canonical).lift E ss a) (f.φ z) (f.tangent v)) :=
  (pull_chart F (D.c x) E _ f (K.normalized E ss a) (K.regular E ss a y n)).2 v


theorem lemma_4_1_tangent (h : D.Hol K (M.left (C.point d)))
    (h' : D.Hol K (M.left (C.point d'))) (x : A.Obj) {z : D.E} (m : z ∈ ball 0 (D.r x))
    {y y' : B.Obj}
    (f : Change B ((M.left (C.point d)).onPoints.comp (D.c x)) (K.c y) z)
    (g : Change B ((M.left (C.point d')).onPoints.comp (D.c x)) (K.c y') z)
    (n : f.φ z ∈ ball 0 (K.r y)) (n' : g.φ z ∈ ball 0 (K.r y')) (v : D.E) :
    restriction E ((K.canonical).lift E ss a) (D.c x) (M.left (C.point d')) g v =
      E.parallel ((M.vertical (A.vertex (D.c x z))).map γ)
        (restriction E ((K.canonical).lift E ss a) (D.c x) (M.left (C.point d)) f v) :=
  (D.pullback K E ss a _ x z g n' v).symm.trans
    ((D.lemma_4_1_chart K M E ss a γ h h' x m v).trans
      (congrArg (E.parallel _) (D.pullback K E ss a _ x z f n v)))

theorem Hol.tangent {D : Normal A} {K : Normal B} {F : A.Map B} (h : D.Hol K F)
    (x : A.Obj) :
    ∃ f : Change B (F.onPoints.comp (D.c x)) (K.c (F.base.obj x)) 0,
      f.φ 0 = 0 ∧ ContDiffAt ℂ ∞ f.φ 0 ∧
      (∀ᶠ z in 𝓝 0, F.base.obj (D.c x z) = K.c (F.base.obj x) (f.φ z)) ∧
      ∃ e : F.base.obj (D.c x 0) = K.c (F.base.obj x) (f.φ 0), f.base = eqToHom e := by
  obtain ⟨φ,m,d,w⟩ := h x
  have n : ∀ᶠ z in 𝓝 0, ContinuousAt φ z :=
    ((d.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ k => k.continuousAt
  let U := {z | F.base.obj (D.c x z) = K.c (F.base.obj x) (φ z) ∧ ContinuousAt φ z}
  refine ⟨⟨U,w.and n,φ,fun z hz => hz.2.continuousWithinAt,
    (d.differentiableAt (by simp)).restrictScalars ℝ,fun z hz => eqToHom hz.1,?_⟩,m,d,w,w.self_of_nhds,rfl⟩
  refine (B.unit.comp ((K.c (F.base.obj x)).continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn φ U from
      fun z hz => hz.2.continuousWithinAt)))).congr ?_
  exact fun z => (trivial_arrow z.property.1).symm

end Normal

end LeanK6.Divisibility.Uniformization
end

