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

public import LeanK6.Rigidity.BoundaryForms.Factor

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


include sem in
theorem block_unique (A B : Block D hm hi) : A = B := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  let c := anchorOf (C:=C) (T:=T) (p:=p) m hi
  obtain ⟨ρ,a,ss,hρ,ha⟩ := A
  obtain ⟨τ,b,tt,hτ,hb⟩ := B
  have e : ρ = τ := MonoidHom.ext (fun g => LinearMap.ext (fun x =>
    (uncutMap_injective _) ((hρ c g x).trans (hτ c g x).symm)))
  subst τ
  let B : Block D hm hi := ⟨ρ,b,tt,hτ,hb⟩
  have eq : a = b := descend_injective hm ρ (B.unique_class sem c (blockClass hm hi ρ a) (ha c))
  subst b
  rfl

variable (μ : Integral ℂ J)
variable [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)


include sem μ hs hC in
theorem lemma_4_2_root :
    ∃! A : Block D hm hi, ∀ (c : Arrival C T p m i) (F : Central hm hi r),
      ((orderedSystem D hm hi c).pullH F.base (orderedClass D hm hi c) =
        (A.dual c F).pushH A.cl) ∧
      (∀ x y (b : x ⟶ y), (orderedPeriods D sem hm hi c).val _ _ (F.base.map b) =
        (A.dual c F).app x (A.integral.val x y b)) ∧
      (∀ x v, orderedField D hm hi c (F.lift x) (F.direction x v) =
        (orderedSystem D hm hi c).parallel (F.compare x) ((A.dual c F).app _ (A.value x v))) ∧
      (∀ x v, (A.projection c F hs hC).app x ((A.dual c F).app x v) = v) ∧
      (∀ z, (orderedSystem D hm hi c).pullZ F.base (orderedPeriods D sem hm hi c) =
        (A.dual c F).pushZ z → z = A.integral) ∧
      ∀ z : ∀ x : Labelled m r, Tangent.RealMap (Ω).K.E (A.coefficients.fiber (rootPoint x.proj)),
        (∀ x v, orderedField D hm hi c (F.lift x) (F.direction x v) =
          (orderedSystem D hm hi c).parallel (F.compare x) ((A.dual c F).app _ (z x v))) →
        z = A.value := by
  obtain ⟨A⟩ := exists_block D sem hm hi μ hs hC
  refine ⟨A,fun c F => ?_,fun B _ => block_unique D sem hm hi B A⟩
  exact ⟨A.dual_class c F,fun _ _ b => A.dual_path sem c F b,A.dual_direction sem c F,
    A.split_dual c F hs hC,A.unique_cocycle sem c F,A.unique_direction sem c F⟩


end LeanK6.Divisibility.RootForms
end
