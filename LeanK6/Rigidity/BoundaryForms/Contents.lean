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

public import LeanK6.Rigidity.BoundaryForms.Distribution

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

variable (μ : Integral ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

namespace Block

variable {D hm hi} (A : Block D hm hi)

omit [Fact (2 ≤ p.length-1)] in
theorem graded_zero : A.gradedForm h = 0 ↔ A.cl = 0 := by
  refine Iff.trans ?_ A.bar_zero
  constructor
  · intro k
    funext b
    refine LinearMap.ext fun v => ?_
    change (show Dual ℂ (Coinvariants.product C T m i).Hom from A.omegaBar b v) = 0
    refine LinearMap.ext fun z => ?_
    obtain ⟨z,rfl⟩ := (Coinvariants.assignment C T h).surjective z
    exact (A.graded_omega h b v z).symm.trans (by rw [k]; rfl)
  · intro k
    funext b
    refine LinearMap.ext fun v => ?_
    change (show Dual ℂ (Coinvariants.Block C T m β) from A.gradedForm h b v) = 0
    exact LinearMap.ext fun z => (A.graded_omega h b v z).trans (by rw [k]; rfl)

def Descent (k : (pieces C T m).index) (hk : hits C T m (tally p) k)
    (g : Coinvariants.contents C T m k = β) : Prop :=
  ∃ B : Block D hm hk, A.byDegree h = B.byDegree g ∧
    ∀ (c : Arrival C T p m k) (d : RootSpace.Factors (cut C T m k) m r),
      (∀ x v, (B.gradedSplit g c d hs hC).app x ((B.gradedDual g c d).app x v) = v) ∧
      (∀ x v, uncut D hm hk c d x ((B.gradedDual g c d).app x v) =
        (Coinvariants.q C T g).dualMap v) ∧
      ∀ w : GradedForm C T m r β, DescendsAt D hm hk g c d w ↔ w = A.gradedForm h

include sem μ hs hC in
theorem every_assignment (k : (pieces C T m).index) (hk : hits C T m (tally p) k)
    (g : Coinvariants.contents C T m k = β) : A.Descent h hs hC k hk g := by
  obtain ⟨B,⟨_,_,w⟩,_⟩ := lemma_4_2_curves D sem hm hk μ hs hC
  refine ⟨B,A.same_system h g B,fun c d =>
    ⟨B.gradedSplit_left g c d hs hC,B.gradedDual_value g c d,?_⟩⟩
  have t := B.graded_descends g c d (((w c d).2 _).mpr rfl)
  have e := A.same_form sem h g B
  intro z
  refine ⟨fun u => (unique_at D hm hk g c d u t).trans e.symm,?_⟩
  intro he
  exact (he.trans e).symm ▸ t

end Block

include sem μ hs hC in
theorem lemma_4_2_contents (s : Coinvariants.Splitting (tally p) β) :
    ∃! A : Block D hm (Coinvariants.hits_choice C T s),
      let u := Coinvariants.read_choice C T m β
      RootSpace.Invariant (A.byDegree u) (A.gradedForm u) ∧
      RootSpace.Computes (A.byDegree u) (A.gradedIntegral u) (A.gradedForm u) ∧
      ∀ (k : (pieces C T m).index) (hk : hits C T m (tally p) k)
        (g : Coinvariants.contents C T m k = β), A.Descent u hs hC k hk g := by
  have t := Coinvariants.hits_choice C T s
  obtain ⟨A,_,_⟩ := lemma_4_2_curves D sem hm t μ hs hC
  let e := Coinvariants.read_choice C T m β
  exact ⟨A,⟨(A.graded_harmonic e).1,(A.graded_harmonic e).2,A.every_assignment sem e μ hs hC⟩,
    fun B _ => block_unique D sem hm t B A⟩

end LeanK6.Divisibility.RootForms
end
