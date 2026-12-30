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

public import LeanK6.Rigidity.Pentagon.Restriction
public import LeanK6.Rigidity.Pentagon.Pullback

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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


variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

variable {m : ℕ} {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
    (c : Arrival C T p m i)
local notation "V" => invSpace (Label.act (wordOf C p))
local notation "Q" => quotientMap C T m i

def fromQuotient (η : Dual ℂ (Q).range) : Dual ℂ V :=
  c.fiber.symm.dualMap (η.comp (Q).rangeRestrict)

theorem fromQuotient_apply (η : Dual ℂ (Q).range)
    (z : invSpace (Action.src (multiAction C T m) i)) :
    fromQuotient c η (c.fiber z) = η ((Q).rangeRestrict z) := by
  change η ((Q).rangeRestrict (c.fiber.symm (c.fiber z))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem fixed_move {g : G} (hg : g ∈ Slots.ribbonMoves c u) (η : Dual ℂ (Q).range) :
    u.T g (fromQuotient c η) = fromQuotient c η := by
  obtain ⟨f,hf,e⟩ := (Slots.ribbonMoves c u).inv_mem hg
  apply c.fiber.dualMap.injective
  have he := e (fromQuotient c η)
  rw [inv_inv] at he
  rw [he]
  apply LinearMap.ext
  intro z
  change fromQuotient c η (c.fiber (onInv _ _ f.toLinearMap ((multiAction C T m).moves f hf) z)) =
    fromQuotient c η (c.fiber z)
  rw [fromQuotient_apply,fromQuotient_apply]
  exact congrArg η (Subtype.ext ((pieces C T m).pass hf z.val))

include hi in
theorem fixed_change {g : Twisted (p.length-1) r}
    (hg : Slots.Change (Slots.DiskInterval (cut C T m i) m) (p.length-1) r g)
    (η : Dual ℂ (Q).range) :
    orderedRep D c g (fromQuotient c η) = fromQuotient c η :=
  fixed_move c (Slots.marked_change D hi c hg) η

open RootComparison.Etale.Gerbe
variable {t s a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ (p.length-1))]
    (K : Join t s (p.length-1) a)

include hi in
theorem nodal_ambiguity (x : RootComparison.Etale.Gerbe.Reading t r)
    (y : RootComparison.Etale.Gerbe.Reading s r)
    (z : RootComparison.Etale.Gerbe.Reading (p.length-1) r)
    (δ ε : z.point ⟶ (sewn K x y).point) (same : fixedOutside K (inv δ ≫ ε))
    (hK : Slots.DiskInterval (cut C T m i) m a (a+s)) (η : Dual ℂ (Q).range) :
    orderedRep D c (z.encode (sewn K x y) ε).val (fromQuotient c η) =
      orderedRep D c (z.encode (sewn K x y) δ).val (fromQuotient c η) := by
  have e := fixed_change D hi c (Slots.Change.node K hK x y z δ ε same) η
  refine Eq.trans ?_ (congrArg (orderedRep D c (z.encode (sewn K x y) δ).val) e)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]

variable {D hi} {hm : 2 ≤ m} (A : Block D hm hi) (F : Central hm hi r)

include sem in
omit [Fact (2 ≤ p.length - 1)] in
theorem applied_quotient (hF : Agrees c A F) (q : Labelled m r) (v : (stack r hm).K.E) :
    letI := fiber_finite (C := C) (T := T) (p := p) m hi
    applied u (orderedMark D c) F q v =
      fromQuotient c (Tangent.differential (stack r hm) ((stack r hm).form A.ρ A.a) q v) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := c.fiber.surjective z
  rw [fromQuotient_apply]
  exact (evaluate sem c A F hF q v w).symm

include sem A in
theorem nodal_form (x : RootComparison.Etale.Gerbe.Reading t r)
    (y : RootComparison.Etale.Gerbe.Reading s r) (z : RootComparison.Etale.Gerbe.Reading (p.length-1) r)
    (δ ε : z.point ⟶ (sewn K x y).point) (same : fixedOutside K (inv δ ≫ ε))
    (hK : Slots.DiskInterval (cut C T m i) m a (a+s)) (q : Labelled m r) (v : (stack r hm).K.E) :
    orderedRep D c (z.encode (sewn K x y) ε).val (applied u (orderedMark D c) F q v) =
      orderedRep D c (z.encode (sewn K x y) δ).val (applied u (orderedMark D c) F q v) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  rw [applied_quotient sem c A F (A.dual_direction sem c F)]
  exact nodal_ambiguity D hi c K x y z δ ε same hK _

end LeanK6.Divisibility.RootForms.Refinement
end
