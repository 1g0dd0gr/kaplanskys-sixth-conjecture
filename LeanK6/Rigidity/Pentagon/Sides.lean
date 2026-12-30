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

public import LeanK6.Rigidity.Pentagon.Period
public import LeanK6.Rigidity.BoundaryForms.Disk

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod

local notation "h₃" => (Nat.le_succ 2)
local notation "h₄" => (Nat.le_add_right 2 2)
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))
variable {i : (pieces C T 4).index} (hi : hits C T 4 (tally p) i)
local notation "M₃" => RibbonOperators.merge C T i
local notation "H" => merge_hits C T i hi
local notation "W" => invSpace (Action.src (multiAction C T 4) i)

open LeanK6.PeriodMaps.Atlas
variable [Fintype ι] (μ : Integral ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ t, (C t).act T.curl = 1)
local notation "K" => chambers r
local notation "D₀" => interval₀ D sem (chambers r) μ

local notation "q₅" => quotientMap C T 4 i

theorem four_chamber (b : Fin 5) (s t : unitInterval) (w : W) :
    onRow C T 3 (centralRows D (chambers r) sem).rows.primitive (M₃ b) (RibbonOperators.glue C T i b w) (parameter b s) -
      onRow C T 3 (centralRows D (chambers r) sem).rows.primitive (M₃ b) (RibbonOperators.glue C T i b w) (parameter b t) =
    restrictedForm D (spheres r) h₃ (anchorOf 3 (H b)) (H b)
      ((K).chamber (parameter b s)) ((K).chamber (parameter b t)) (RibbonOperators.glue C T i b w) :=
  LinearMap.congr_fun (central_value D sem (chambers r) _ _ (H b)) _

variable {w : Labelled 4 r → Labelled 4 r → Dual ℂ (pieces C T 4).total}
    (hw : Descent D (spheres r) (m := 4) (Nat.le_add_right 2 2) μ w)

include sem hw in
omit [Fintype ι] in
theorem five_chamber (s t : Pentagon.Point) (z : W) :
    w ((K).pentagon s) ((K).pentagon x₀) ((q₅) z) -
      w ((K).pentagon t) ((K).pentagon x₀) ((q₅) z) =
    restrictedForm D (spheres r) h₄ (anchorOf 4 hi) hi ((K).pentagon s) ((K).pentagon t) z := by
  let c := anchorOf (C := C) (T := T) (p := p) 4 hi
  have := fiber_finite (C := C) (T := T) (p := p) 4 hi
  erw [hw.pull i hi c,hw.pull i hi c]
  exact LinearMap.congr_fun (theory.form_sub (stack (m := 4) r h₄) _
    (restriction_semisimple D (spheres r) sem h₄ c hi) (cls (restriction D c hi).period)
    ((K).pentagon s) ((K).pentagon t) ((K).pentagon x₀)) z

variable [IsSemisimpleRing J] (b : Fin 5)
    (A : Block D (m := 3) (Nat.le_succ 2) (merge_hits C T i hi b))
    (B : Block D (m := 4) (Nat.le_add_right 2 2) hi)

include hs hC hw A B in
theorem edge_by_pull (L : ChamberLift (chambers r)) (x : W)
    (z : Payload ℂ (DiskAlg C T) 3)
    (hz : z = (bundles C T).q (M₃ b) (RibbonOperators.glue C T i b x).val) :
    Form.Compare D₀ (chamberForm (chambers r) L w) (Atlas.value ℂ z)
      (Atlas.value ℂ ((chamber C T).q i x.val)) (parameter b) (road b).2.2 := by
  subst z
  intro t l l' _ _
  apply Filter.Eventually.of_forall
  intro s
  let j := RibbonOperators.merge C T i b
  let v := RibbonOperators.glue C T i b x
  let path := (road b).2.2
  change ((D₀).g l (parameter b s)).toAdd ((pieces C T 3).q j v.val) -
      ((D₀).g l (parameter b t)).toAdd ((pieces C T 3).q j v.val) =
    w (L.map (path s)) (L.map x₀) (quotientMap C T 4 i x) -
      w (L.map (path t)) (L.map x₀) (quotientMap C T 4 i x)
  unfold path
  rw [L.boundary b s,L.boundary b t,L.corner,descended_at,descended_at]
  refine (four_chamber D sem hi b s t x).trans (Eq.trans ?_
    (five_chamber D sem hi μ hw _ _ x).symm)
  have h := integrated_leaves sem b A B hs hC (Graft.Arrangement.standard _ _ _ 0)
    (Graft.Arrangement.specialize _ _ _)
    ((K).chamber (parameter b s)) ((K).chamber (parameter b t)) x
  rw [along,along] at h
  exact h

end LeanK6.Divisibility.RootForms.Refinement
end
