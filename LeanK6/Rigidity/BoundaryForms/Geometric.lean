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

public import LeanK6.Rigidity.BoundaryForms.PullForm
public import LeanK6.Rigidity.BoundaryForms.Correspondence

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
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)

namespace Block

variable {D hm hi} (A : Block D hm hi) (c : Arrival C T p m i) (F : Central hm hi r)
local notation "Ω" => stack r hm


abbrev form : Form hm A.coefficients := baseField hm A.coefficients A.cl

theorem form_equivariant : Equivariant hm A.coefficients A.form :=
  fun g e v => field_jump hm _ A.semisimple _ g e v

theorem form_derivative : Differentiates hm A.coefficients A.integral A.form :=
  differentiates hm _ A.semisimple _

theorem form_lift (p : Labelled m r) (v : (Ω).K.E) :
    A.form p.proj (fromLift hm p v) = A.value p v :=
  field_lift hm _ A.semisimple _ p v

theorem form_zero : A.form = 0 ↔ A.cl = 0 :=
  field_class_iff hm _ A.semisimple _

include sem in
theorem pull_form (x : Stable m r) (v : (Ω).K.E) :
    F.pullValue (orderedSystem D hm hi c)
      (baseField (arity hm hi) (orderedSystem D hm hi c) (orderedClass D hm hi c)) x v =
    (A.dual c F).app (rootPoint x) (A.form x v) := by
  have tt := RootForms.semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  rw [F.pullValue_eq _ tt,A.dual_class c F]
  exact base_push hm _ A.semisimple _ (F.admissible.semisimple _ tt) _ x v

include sem in
theorem unique_pull (w : Form hm A.coefficients) (hw : ∀ x v,
    F.pullValue (orderedSystem D hm hi c)
      (baseField (arity hm hi) (orderedSystem D hm hi c) (orderedClass D hm hi c)) x v =
    (A.dual c F).app (rootPoint x) (w x v)) : w = A.form := by
  funext x
  exact LinearMap.ext fun v => A.dual_injective c F _ ((hw x v).symm.trans (A.pull_form sem c F x v))

include sem in
theorem specializes (x : Stable m r) (v : (Ω).K.E) :
    (specialize D hm hi c F).app (rootPoint x)
      (F.pullValue (orderedSystem D hm hi c)
        (baseField (arity hm hi) (orderedSystem D hm hi c) (orderedClass D hm hi c)) x v) =
    (A.inclusion c).app (rootPoint x) (A.form x v) := by
  rw [A.pull_form sem c F,A.dual_app]

include sem in
theorem pull_zero :
    (∀ x v, F.pullValue (orderedSystem D hm hi c)
      (baseField (arity hm hi) (orderedSystem D hm hi c) (orderedClass D hm hi c)) x v = 0) ↔
      A.form = 0 := by
  have tt := RootForms.semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  rw [F.pullValue_zero _ tt,specialize_zero D sem hm hi c F,A.zero_iff sem c,A.form_zero]

end Block

variable (μ : Integral ℂ J)
variable [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)


include sem μ hs hC in
theorem geometric_lemma_4_2 :
    ∃! A : Block D hm hi, Equivariant hm A.coefficients A.form ∧
      Differentiates hm A.coefficients A.integral A.form ∧
      ∀ (c : Arrival C T p m i) (F : Central hm hi r),
        (∀ x v, F.pullValue (orderedSystem D hm hi c)
          (baseField (arity hm hi) (orderedSystem D hm hi c) (orderedClass D hm hi c)) x v =
          (A.dual c F).app (rootPoint x) (A.form x v)) ∧
        ∀ w : Form hm A.coefficients, (∀ x v, F.pullValue (orderedSystem D hm hi c)
          (baseField (arity hm hi) (orderedSystem D hm hi c) (orderedClass D hm hi c)) x v =
          (A.dual c F).app (rootPoint x) (w x v)) → w = A.form := by
  obtain ⟨A,_,_⟩ := lemma_4_2_root D sem hm hi μ hs hC
  exact ⟨A,⟨A.form_equivariant,A.form_derivative,fun c F =>
    ⟨A.pull_form sem c F,A.unique_pull sem c F⟩⟩,fun B _ => block_unique D sem hm hi B A⟩


end LeanK6.Divisibility.RootForms
end
