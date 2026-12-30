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

public import LeanK6.Rigidity.DiskTransport.Curves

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
variable [Fact (2 ≤ m)] [Fact (2 ≤ p.length-1)] [IsSemisimpleRing J]
local notation "H₀" => Coinvariants.homUnit (Action.src (multiAction C T m) i)
local notation "H₁" => Coinvariants.homUnit (Label.act (Coinvariants.factors C T m i))
local notation "U" => centralFamily hm hi r

variable (c : Arrival C T p m i) (d : RootSpace.Factors (cut C T m i) m r)
local notation "F" => RootSpace.atFactor (centralFamily hm hi r) d
local notation "L" => orderedSystem D hm hi c
local notation "a" => orderedClass D hm hi c

namespace Block

variable {D hm hi} (A : Block D hm hi)

def equation (w : RootSpace.OneForm A.quotient) : Prop :=
  ∀ (b : RootCurve m r) (v : Directions m r),
    pullForm (F) (L) (a) b v = (A.pDual c d).app (point b) (w b v)

theorem equation_iff (w : RootSpace.OneForm A.quotient) :
    A.equation c d w ↔ ∀ (b : RootCurve m r) (v : Directions m r),
      uncut D hm hi c d (point b)
        (RootSpace.intrinsic ((L).pull fromCurves) ((L).pullH fromCurves (a))
          ((mapCurves (F)).obj b) (RootSpace.differential (F) b v)) =
      (Coinvariants.pHom C T m i).dualMap (w b v) := by
  constructor
  · intro k b v
    exact (congrArg (uncut D hm hi c d (point b)) (k b v)).trans
      (A.pDual_value c d (point b) (w b v))
  · intro k b v
    apply (uncut D hm hi c d (point b)).injective
    rw [A.pDual_value]
    exact k b v

theorem descends (h : A.FactorsOnCurves c (F) A.onCurvesForm) :
    A.equation c d A.omegaBar := by
  intro b v
  exact (h b v).trans (by rw [A.bar_value,A.pDual_eq])

include sem in
theorem move_equation {d' : RootSpace.Factors (cut C T m i) m r} (γ : d ⟶ d')
    {w : RootSpace.OneForm A.quotient} (h : A.equation c d w) : A.equation c d' w := by
  have ss : (L).Semisimple := RootForms.semisimple _ _ (ordered_semisimple D sem c)
  intro b v
  have t := RootSpace.product_transport (U) ((L).pull fromCurves)
    (from_admissible.semisimple (L) ss) ((L).pullH fromCurves (a)) γ b v
  exact t.trans ((congrArg _ (h b v)).trans (A.transport_pDual c γ (point b) (w b v)))

theorem equation_unique (h : A.equation c d A.omegaBar) (w : RootSpace.OneForm A.quotient) :
    A.equation c d w ↔ w = A.omegaBar :=
  ⟨fun k => funext fun b => LinearMap.ext fun v =>
    A.pDual_injective c d (point b) ((k b v).symm.trans (h b v)),fun e => e.symm ▸ h⟩

end Block

variable (μ : Integral ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

include sem μ hs hC in
theorem lemma_4_2_curves :
    ∃! A : Block D hm hi,
      RootSpace.Invariant A.quotient A.omegaBar ∧
      RootSpace.Computes A.quotient A.integralBar A.omegaBar ∧
      ∀ (c : Arrival C T p m i) (d : RootSpace.Factors (cut C T m i) m r),
        (∀ x v, (A.pSplit c d hs hC).app x ((A.pDual c d).app x v) = v) ∧
        ∀ w : RootSpace.OneForm A.quotient, A.equation c d w ↔ w = A.omegaBar := by
  obtain ⟨A,⟨_,_,h⟩,_⟩ := rooted_lemma_4_2 D sem hm hi μ hs hC
  refine ⟨A,⟨A.harmonic_bar.1,A.harmonic_bar.2,?_⟩,fun B _ => block_unique D sem hm hi B A⟩
  intro z y
  let y₀ := RootSpace.originFactors (cut C T m i) m r
  let K := RootSpace.atFactor (centralFamily hm hi r) y₀
  have init := A.descends z y₀ (((h z K).2 A.onCurvesForm).mpr rfl)
  obtain ⟨γ⟩ := RootSpace.connected y₀ y
  have w := A.move_equation sem z y₀ γ init
  exact ⟨A.pSplit_left z y hs hC,A.equation_unique z y w⟩

end LeanK6.Divisibility.RootForms
end
