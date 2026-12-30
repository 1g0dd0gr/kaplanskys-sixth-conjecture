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

public import LeanK6.Rigidity.BoundaryForms.Contents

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
open Cochain Canonical Moduli Elliptic Topology Filter BoundaryRigidity
open scoped Classical RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable
open scoped unitInterval TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)

open RootSpace
variable [Fintype ι] [Fact (2 ≤ m)] [IsSemisimpleRing J]
    {β : Fin (m+1) → ι → ℕ} (h : Coinvariants.contents C T m i = β)

variable [Fact (2 ≤ p.length-1)]

variable (c : Arrival C T p m i) (d : RootSpace.Factors (cut C T m i) m r)
local notation "F" => RootSpace.atFactor (centralFamily hm hi r) d
local notation "L" => orderedSystem D hm hi c
local notation "a" => orderedClass D hm hi c

variable (μ : Integral ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

include sem h μ hs hC in
theorem zero_on_disk (s : Coinvariants.Splitting (tally p) β)
    (hz : ∀ A : Block D hm (Coinvariants.hits_choice C T s), A.cl = 0) :
    RootSpace.pullForm (F) (L) (a) = 0 := by
  obtain ⟨A,⟨_,_,hA⟩,_⟩ := lemma_4_2_contents D sem hm μ hs hC s
  let g := Coinvariants.read_choice C T m β
  have z := (A.graded_zero g).mpr (hz A)
  obtain ⟨_,_,w⟩ := hA i hi h
  have he := ((w c d).2.2 0).mpr z.symm
  funext b
  refine LinearMap.ext fun v => ?_
  let u := uncut D hm hi c d (RootSpace.point b)
  apply u.injective
  exact (he b v).trans ((map_zero (Coinvariants.q C T h).dualMap).trans (map_zero u).symm)

end LeanK6.Divisibility.RootForms
end
