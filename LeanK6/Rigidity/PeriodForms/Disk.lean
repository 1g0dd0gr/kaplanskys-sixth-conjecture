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

public import LeanK6.Rigidity.PeriodForms.Maps
public import LeanK6.Rigidity.DiskPeriods.Descent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open Cochain Canonical Elliptic Module
open Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.BoundaryRigidity.Tangent
variable {A B D N : Cover} (s : Model A) (t : Model B)
    {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

open LeanK6.PeriodMaps.Family InvariantIntegral FourFaces Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J] [IsSemisimpleRing J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (M : TwistedSpheres theory r) (sem : Semisimple (u.T.comp D.disk))
  {m : ℕ} (hm : 2 ≤ m) (μ : Integral ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)

local notation "Q" => LinearMap.range (quotientMap C T m i)
local notation "j" => uncutMap (quotientMap C T m i)
abbrev sphereModel {r m : ℕ} (M : TwistedSpheres theory r) (hm : 2 ≤ m) :
    Model (M.cover m) := M.str m hm

local notation "Ω" => sphereModel M hm

include sem μ hs hC

theorem lemma_4_2 :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    ∃ (ρ : Twisted m r →* End ℂ (Dual ℂ Q)) (a : H1 ρ), Semisimple ρ ∧
      (∀ (c : Arrival C T p m i) g η, j (ρ g η) = (restriction D c hi).T g (j η)) ∧
      (∀ (c : Arrival C T p m i) x v,
        differential Ω (restrictedForm D M hm c hi) x v =
          j (differential Ω ((Ω).form ρ a) x v)) ∧
      ∀ η : M.X m → RealMap (Ω).K.E (Dual ℂ Q),
        (∀ (c : Arrival C T p m i) x v,
          differential Ω (restrictedForm D M hm c hi) x v = j (η x v)) →
        η = differential Ω ((Ω).form ρ a) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  obtain ⟨w,hw,_,harm⟩ := Disks.lemma_4_2 D M sem hm μ hs hC
  obtain ⟨ρ,a,hρ,flat,ha⟩ := harm i hi
  have he (c : Arrival C T p m i) (x : M.X m) (v : (Ω).K.E) :
      differential Ω (restrictedForm D M hm c hi) x v = j (differential Ω ((Ω).form ρ a) x v) := by
    apply (regular Ω ρ hρ a).map j
    intro y z
    apply LinearMap.ext
    intro b
    exact ((hw.pull i hi c y z b).symm.trans (ha y z ((quotientMap C T m i).rangeRestrict b)).symm)
  refine ⟨ρ,a,hρ,flat,he,fun η hη => ?_⟩
  let c := anchorOf (C:=C) (T:=T) (p:=p) m hi
  funext x
  exact LinearMap.ext fun v => (uncutMap_injective _) ((hη c x v).symm.trans (he c x v))

theorem zero_of_anchor
    (hz : cls (restriction D (anchorOf m hi) hi).period = 0)
    (c : Arrival C T p m i) (x : M.X m) (v : (Ω).K.E) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    differential Ω (restrictedForm D M hm c hi) x v = 0 := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  obtain ⟨ρ,a,hρ,_,he,_⟩ := lemma_4_2 D M sem hm μ hs hC hi
  have h : a = 0 := by
    refine class_zero_of_differential (s:=Ω) ρ hρ a (fun y z => ?_)
    apply uncutMap_injective (quotientMap C T m i)
    rw [← he (anchorOf m hi) y z,map_zero]
    unfold restrictedForm
    rw [hz,map_zero]
    exact differential_zero Ω y z
  rw [he c x v,h,map_zero,differential_zero,map_zero]

end LeanK6.Divisibility.BoundaryRigidity.Tangent
end
