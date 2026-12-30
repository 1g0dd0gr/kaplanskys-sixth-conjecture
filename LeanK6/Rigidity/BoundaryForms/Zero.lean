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

public import LeanK6.Rigidity.BoundaryForms.Field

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
open Cochain Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open ClosedHermitianForm (coords)
open BoundaryRigidity

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb)
    (ss : E.Semisimple) (a : E.H)

def Vanishes : Prop :=
  ∀ x y (b : x ⟶ y), ((rootCanonical hm).lift E ss a).val x y b = 0

theorem vanishes_iff : Vanishes hm E ss a ↔ a = 0 := by
  constructor
  · intro h
    have e : (rootCanonical hm).lift E ss a = 0 :=
      Subtype.ext (funext fun x => funext fun y => funext (h x y))
    rw [← (rootCanonical hm).represents E ss a,e,map_zero]
  · rintro rfl x y b
    rw [map_zero]
    rfl

theorem lift_zero_iff (p : Labelled m r) :
    Point.restrict (E.pull (rootModel hm)) (modelPoint p) (E.pullH (rootModel hm) a) = 0 ↔
      a = 0 := by
  rw [map_eq_zero_iff _ (Point.restrict_injective _ _)]
  exact map_eq_zero_iff (E.pullH (rootModel hm)) ((rootResolution hm).injectiveH E)

theorem chart_zero_iff :
    (∀ (γ : C(ℝ,Labelled m r)) (v : (stack r hm).K.E), Line hm γ v →
      HasValue (Atlas.primitive (A := rootAtlas m r) E ((rootCanonical hm).lift E ss a)
        (𝟭 _) (project γ)) 0) ↔ a = 0 := by
  rw [← atLift_zero_iff hm E ss]
  constructor
  · intro h p v
    obtain ⟨γ,rfl,hγ⟩ := exists_line hm p v
    exact (derivative hm E ss a hγ).unique (h γ v hγ)
  · intro h γ v hγ
    exact (h _ v) ▸ derivative hm E ss a hγ

namespace Vanishes

variable {hm E ss a} (h : Vanishes hm E ss a)
include h

theorem cl : a = 0 := (vanishes_iff hm E ss a).mp h

theorem lift (p : Labelled m r) :
    Point.restrict (E.pull (rootModel hm)) (modelPoint p) (E.pullH (rootModel hm) a) = 0 :=
  (lift_zero_iff hm E a p).mpr h.cl

theorem tangent (p : Labelled m r) (v : (stack r hm).K.E) : atLift hm E a p v = 0 :=
  (atLift_zero_iff hm E ss a).mpr h.cl p v

theorem chart {A : Orbifold.Atlas} (F : A.Orb ⥤ (rootAtlas m r).Orb) (γ : C(ℝ,A.Obj)) :
    HasValue (Atlas.primitive (A := A) E ((rootCanonical hm).lift E ss a) F γ) 0 := by
  intro ℓ
  simp only [Atlas.primitive,h _ _ _,map_zero]
  exact hasDerivAt_const _ _

theorem pull {l : ℕ} (hl : 2 ≤ l) {F : (rootAtlas l r).Orb ⥤ (rootAtlas m r).Orb}
    (hf : (rootCanonical hl).Admissible (rootCanonical hm) F) :
    Vanishes hl (E.pull F) (hf.semisimple E ss) (E.pullH F a) := by
  rw [vanishes_iff,h.cl,map_zero]

end Vanishes


end LeanK6.Divisibility.RootForms
end
