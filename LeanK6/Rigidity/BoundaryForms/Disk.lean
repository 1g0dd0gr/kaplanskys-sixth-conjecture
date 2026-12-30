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

public import LeanK6.Rigidity.BoundaryForms.Unique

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
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)

local notation "Q" => LinearMap.range (quotientMap C T m i)
local notation "j" => uncutMap (quotientMap C T m i)
local notation "Ω" => stack r hm


variable (μ : Integral ℂ J)
variable [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)


include sem μ hs hC

theorem lemma_4_2 :
    ∃ w : Labelled m r → Labelled m r → Dual ℂ (pieces C T m).total,
      Descent D (spheres r) hm μ w ∧
      (∀ w', Descent D (spheres r) hm μ w' → w' = w) ∧
      ∀ k (hk : hits C T m (tally p) k),
        letI := fiber_finite (C:=C) (T:=T) (p:=p) m hk
        ∃ A : Block D hm hk, ∀ (x y : Labelled m r) (b : rootPoint x.proj ⟶ rootPoint y.proj)
          (z : LinearMap.range (quotientMap C T m k)),
          read hm A.ρ x (A.integral.val _ _ b) z = w (root_paths hm x y b • y) x z.val := by
  obtain ⟨w,hw,unique,harm⟩ := Disks.lemma_4_2 D (spheres r) sem hm μ hs hC
  refine ⟨w,hw,unique,?_⟩
  intro i hi
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  obtain ⟨ρ,a,ss,hj,ha⟩ := harm i hi
  have pull (c : Arrival C T p m i) :
      arrivalClass D hm hi c =
        (blockInsert D hm hi ρ c (hj c)).pushH (blockClass hm hi ρ a) := by
    have tt := restriction_semisimple D (spheres r) sem hm c hi
    apply (class_equivalence hm ρ (restriction D c hi).T _ (hj c) ss tt a
      (cls (restriction D c hi).period)).mpr
    apply (period_equivalence hm ρ (restriction D c hi).T _ (hj c) ss tt a
      (cls (restriction D c hi).period)).mpr
    intro x y
    exact LinearMap.ext fun v => (hw.pull i hi c x y v).symm.trans
      (ha x y ((quotientMap C T m i).rangeRestrict v)).symm
  refine ⟨⟨ρ,a,ss,hj,pull⟩,fun x y b z => ?_⟩
  exact (congrArg (fun η => η z) (read_periods hm ρ ss a x y b)).trans (ha _ _ z)

theorem exists_block : Nonempty (Block D hm hi) := by
  obtain ⟨_,_,_,h⟩ := lemma_4_2 D sem hm μ hs hC
  obtain ⟨A,_⟩ := h i hi
  exact ⟨A⟩

theorem lemma_4_2_cover :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    ∃ (ρ : Twisted m r →* End ℂ (Dual ℂ Q)) (a : H1 ρ), Semisimple ρ ∧
      (∀ (c : Arrival C T p m i) g η, j (ρ g η) = (restriction D c hi).T g (j η)) ∧
      (∀ (c : Arrival C T p m i) x v,
        Tangent.differential Ω (restrictedForm D (spheres r) hm c hi) x v =
          j (Tangent.differential Ω ((Ω).form ρ a) x v)) ∧
      ∀ η : Labelled m r → Tangent.RealMap (Ω).K.E (Dual ℂ Q),
        (∀ (c : Arrival C T p m i) x v,
          Tangent.differential Ω (restrictedForm D (spheres r) hm c hi) x v = j (η x v)) →
        η = Tangent.differential Ω ((Ω).form ρ a) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  obtain ⟨A⟩ := exists_block D sem hm hi μ hs hC
  refine ⟨A.ρ,A.a,A.split,A.intertwines,A.pull_differential sem,fun η hη => ?_⟩
  let c := anchorOf (C:=C) (T:=T) (p:=p) m hi
  funext x
  exact LinearMap.ext fun v => (uncutMap_injective _) ((hη c x v).symm.trans
    (A.pull_differential sem c x v))


end LeanK6.Divisibility.RootForms
end
