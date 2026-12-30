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

public import LeanK6.Moduli.Stacks.GeneralForms.RootChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

open Spheres Moduli Cochain
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {m n r : ℕ} [NeZero r] (hm : 2 ≤ m) (hn : 2 ≤ n)

variable {D : Orbifold.Atlas} (M : Atlas.Family (rootAtlas m r) D (rootAtlas n r))
    {d d' : D.Obj}
  (E : LocalSystem (rootAtlas n r).Orb) (ss : E.Semisimple) (z : E.H)

theorem root_lemma_4_1 (γ : D.vertex d ⟶ D.vertex d')
    (φ : (roots hm).Lift (roots hn) (M.left d).induced)
    (ψ : (roots hm).Lift (roots hn) (M.left d').induced)
    (p : Labelled m r) (v : (stack r hm).K.E) :
    rootPull hm hn (F := M.left d') ψ p E ss z v =
    E.parallel ((M.vertical (rootPoint (window hm p 0).proj)).map γ)
      (rootPull hm hn (F := M.left d) φ p E ss z v) :=
  analytic_lemma_4_1 (rootTests hm) (rootTests hn) (root_spans hm) E _ (root_tested hn E ss z)
    M γ (fun _ => ⟨(),⟨φ⟩⟩) (fun _ => ⟨(),⟨ψ⟩⟩) (source hm p)
    (change hm hn (F:=M.left d) φ p) (change hm hn (F:=M.left d') ψ p)
    (i:=()) (j:=()) (target_chart hm hn (F:=M.left d) φ p)
    (target_chart hm hn (F:=M.left d') ψ p) v

variable {s a : ℕ} (J : Join m s n a) (hs : 2 ≤ s)

def complement (q : Labelled s r) : (rootAtlas s r).Obj :=
  (Action.chartHomeo (rooted s r)).symm q.proj

def clutchLift (q : Labelled s r) :
    (roots hm).Lift (roots hn) ((rootClutch J r).left (complement q)).induced where
  map := (labelledClutch J r).comp ((labelled m r).left (labelled s r) q)
  hol := theory.comp (theory.alg_left (stack r hm) (stack r hs) q) (clutch_algebraic J r hm hs hn)
  square := model_clutch_horizontal J hm hs hn q

abbrev clutchPull (p : Labelled m r) (q : Labelled s r) :=
  rootPull hm hn (F := (rootClutch J r).left (complement q)) (clutchLift hm hn J hs q) p E ss z

theorem clutch_lemma_4_1 {q q' : Labelled s r} (γ : rootPoint q.proj ⟶ rootPoint q'.proj)
    (p : Labelled m r) (v : (stack r hm).K.E) :
    clutchPull hm hn E ss z J hs p q' v =
      E.parallel (((rootClutch J r).vertical (rootPoint (window hm p 0).proj)).map γ)
        (clutchPull hm hn E ss z J hs p q v) :=
  root_lemma_4_1 hm hn (rootClutch J r) E ss z (d:=complement q) (d':=complement q') γ
    (clutchLift hm hn J hs q) (clutchLift hm hn J hs q') p v

include hs hn ss in
theorem clutch_model_transport {q q' : Labelled s r} (γ : rootPoint q.proj ⟶ rootPoint q'.proj)
    (p : Labelled m r) (v : (stack r hm).K.E) :
    let f := (rootClutch J r).horizontal (rootPoint q.proj)
    let g := (rootClutch J r).horizontal (rootPoint q'.proj)
    (roots hm).atModel (E.pull g) (E.pullH g z) (modelPoint p) v =
      E.parallel (((rootClutch J r).vertical (rootPoint p.proj)).map γ)
        ((roots hm).atModel (E.pull f) (E.pullH f z) (modelPoint p) v) := by
  have h := clutch_lemma_4_1 hm hn E ss z J hs γ p v
  unfold clutchPull at h
  rw [root_pull_model,root_pull_model] at h
  rw [← window_center hm p]
  exact h


end LeanK6.Divisibility.GeneralForms
end
