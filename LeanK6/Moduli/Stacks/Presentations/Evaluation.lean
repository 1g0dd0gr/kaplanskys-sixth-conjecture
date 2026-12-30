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

public import LeanK6.Moduli.Stacks.Presentations.Lemma41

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

namespace Map

variable {A D Z : MetricPresentation} (f : Map A D Z)

theorem on_source (i : A.I) (j : D.I) (d : (D.charts j).Orb)
    {x y : (A.charts i).Orb} (r : x ⟶ y) :
    (f.fiber ((D.includePart j).obj d)).map ((A.includePart i).map r) =
      (Z.includePart (f.target i j)).map (((f.parts i j).obj d).map r) := by
  have h := f.on_part i j d
  exact eq_of_heq (show HEq ((A.includePart i ⋙ f.fiber ((D.includePart j).obj d)).map r)
    ((((f.parts i j).obj d) ⋙ Z.includePart (f.target i j)).map r) from
      (show ∀ F G : (A.charts i).Orb ⥤ Z.Orb, F = G → HEq (F.map r) (G.map r) from
        fun _ _ e => e ▸ HEq.rfl) _ _ h)

variable (E : LocalSystem Z.Orb) (ss : E.Semisimple) (a : E.H)

theorem pull_component (i : A.I) (j : D.I) (d : (D.charts j).Orb) (x : (A.charts i).Orb) :
    (f.pullForm E ss a ((D.includePart j).obj d) i).val x =
      ((f.alg i j).pullForm (A.metric i) (D.metric j) (Z.metric (f.target i j))
        (E.pull (Z.includePart (f.target i j))) (Z.piece E ss (f.target i j))
        (E.pullH (Z.includePart (f.target i j)) a) d).val x := by
  let C := Z.canonical.lift E ss a
  let F := f.fiber ((D.includePart j).obj d)
  let G := (f.parts i j).obj d
  let m := f.target i j
  let L := E.pull (Z.includePart m)
  let B := (Z.normal m).canonical.lift L (Z.piece E ss m) (E.pullH (Z.includePart m) a)
  have e : (fun z => C.val _ _ (F.map ((A.includePart i).map ((A.normal i).leg x z)))) =
      (fun z => B.val _ _ (G.map ((A.normal i).leg x z))) := by
    funext z
    have t := f.on_source i j d ((A.normal i).leg x z)
    exact (congrArg (C.val _ _) t).trans
      (lift_apply Z.charts (fun k => (Z.normal k).canonical) E ss a
        (G.map ((A.normal i).leg x z)))
  exact congrArg (fun g => GeneralForms.derivative g 0) e

abbrev Branch (i : A.I) (j : D.I) (d : (D.charts j).Orb) (x : (A.charts i).Orb) :=
  Normal.Branch (A.normal i) (Z.normal (f.target i j)) ((f.parts i j).obj d) x

theorem has_branch (i : A.I) (j : D.I) (d : (D.charts j).Orb) (x : (A.charts i).Orb) :
    Nonempty (f.Branch i j d x) :=
  (Normal.analytic_iff.mp
    ((f.alg i j).regular (A.metric i) (D.metric j) (Z.metric (f.target i j)) d)).2 x

theorem formula (i : A.I) (j : D.I) (d : (D.charts j).Orb) (x : (A.charts i).Orb)
    (b : f.Branch i j d x) (v : (A.part i).V) :
    (f.pullForm E ss a ((D.includePart j).obj d) i).val x v =
      E.T ((Z.includePart (f.target i j)).map b.arrow)
        ((Z.harmonic E ss a (f.target i j)).val b.point (b.tangent v)) := by
  rw [f.pull_component]
  exact ((f.alg i j).regular (A.metric i) (D.metric j) (Z.metric (f.target i j)) d).formula
    (E.pull (Z.includePart (f.target i j))) (Z.piece E ss (f.target i j))
    (E.pullH (Z.includePart (f.target i j)) a) b v

end Map

end LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
end
