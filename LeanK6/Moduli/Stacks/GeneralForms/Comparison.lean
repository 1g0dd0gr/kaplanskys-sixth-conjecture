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

public import LeanK6.Moduli.Stacks.GeneralForms.GlobalIntegral
public import LeanK6.Moduli.Stacks.GeneralForms.WeakTransport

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

variable {A B D : Orbifold.Atlas}


variable {ι : Type*} (C : ι → Neighborhood A) (cover : ∀ x, ∃ i, x ∈ (C i).O)
    {E L : LocalSystem A.Orb} {b : E.Z} {c : L.Z}
    (hb : Closed C b) (hc : Closed C c) (P : E.Flat L)

include cover hb hc in
theorem integral_flat (e : c = P.pushZ b) {x y : A.Orb} {p : x ⟶ y} {v : E.fiber x}
    (hv : Integral C E b p v) : Integral C L c p (P.app x v) := by
  rw [periods C L c cover hc,hv.value _ _ _ hb,e]
  rfl

include cover hb hc in
theorem integral_compare (e : c = P.pushZ b) {x y : A.Orb} {p : x ⟶ y}
    {v : E.fiber x} {w : L.fiber x} (hv : Integral C E b p v) (hw : Integral C L c p w) :
    w = P.app x v :=
  (unique_period C L c cover hc p).unique hw (integral_flat C cover hb hc P e hv)

variable [Fintype ι] (S : LocalSystem B.Orb) (z : S.Z) (M : Atlas.Family A D B)
    {d d' : D.Orb} (γ : d ⟶ d')
    (H : ∀ i, Density (C i) (S.pull (M.horizontal d')))
    (hf : WeakHarmonic C (fun i => (H i).pull (FlatIso.ofPath S (M.tracks γ)))
      (S.pullZ (M.horizontal d) z))
    (hg : WeakHarmonic C H (S.pullZ (M.horizontal d') z))

include cover hf hg in
theorem integral_lemma_4_1 {x y : A.Orb} {p : x ⟶ y}
    {v : S.fiber ((M.horizontal d).obj x)} {w : S.fiber ((M.horizontal d').obj x)}
    (hv : Integral C _ (S.pullZ (M.horizontal d) z) p v)
    (hw : Integral C _ (S.pullZ (M.horizontal d') z) p w) :
    w = S.parallel ((M.vertical x).map γ) v :=
  integral_compare C cover hf.toClosed hg.toClosed (S.forward (M.tracks γ))
    (weak_homotopy C cover S z (M.tracks γ) H hf hg) hv hw


end LeanK6.Divisibility.GeneralForms
end
