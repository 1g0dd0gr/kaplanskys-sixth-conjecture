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

public import LeanK6.Moduli.Stacks.GeneralForms.Flat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms


open MeasureTheory
variable {A : Orbifold.Atlas} {I : Type*}


variable {E L : LocalSystem A.Orb}

namespace Density

variable {C : Neighborhood A} (D : Density C L) (T : FlatIso E L)

def pull : Density C E where
  meas := D.meas
  μ := D.μ
  full := D.full
  H x := (D.H x).compl₁₂ (C.frame T.forward 0).toLinearMap (C.frame T.forward 0).toLinearMap
  positive x u hu := D.positive x (C.frame T.forward 0 u) (fun h => hu (by
    rw [← C.frame_cancel T 0 u,h,map_zero]))
  continuous := D.continuous.comp (continuous_fst.prodMk
    (((C.frame T.forward 0).continuous.comp continuous_snd.fst).prodMk
      ((C.frame T.forward 0).continuous.comp continuous_snd.snd)))

theorem pairing_pull {b c : E.Z} (hb : C.Smooth E b) (hc : C.Smooth E c) :
    D.pairing (T.forward.pushZ b) (T.forward.pushZ c) = (D.pull T).pairing b c := by
  funext t
  rw [pairing,hb.slope_push,hc.slope_push]
  rfl

theorem integral_pull {b c : E.Z} (hb : C.Smooth E b) (hc : C.Smooth E c) :
    D.integral (T.forward.pushZ b) (T.forward.pushZ c) = (D.pull T).integral b c := by
  unfold integral
  rw [pairing_pull D T hb hc]
  rfl

theorem finite_pull {b c : E.Z} (hb : C.Smooth E b) (hc : C.Smooth E c) :
    D.FinitePair (T.forward.pushZ b) (T.forward.pushZ c) ↔ (D.pull T).FinitePair b c := by
  unfold FinitePair
  rw [pairing_pull D T hb hc]
  rfl

end Density

variable [Fintype I] {C : I → Neighborhood A} {D : ∀ i, Density (C i) L}

theorem Orthogonal.push (T : FlatIso E L) {b c : E.Z} (hb : Closed C b) (hc : Closed C c)
    (h : Orthogonal C (fun i => (D i).pull T) b c) :
    Orthogonal C D (T.forward.pushZ b) (T.forward.pushZ c) := by
  refine ⟨fun i => ((D i).finite_pull T (hb.smooth i) (hc.smooth i)).mpr (h.1 i),?_⟩
  unfold Pairing
  simp_rw [fun i => (D i).integral_pull T (hb.smooth i) (hc.smooth i)]
  exact h.2

theorem WeakHarmonic.push (T : FlatIso E L) {b : E.Z}
    (h : WeakHarmonic C (fun i => (D i).pull T) b) :
    WeakHarmonic C D (T.forward.pushZ b) := by
  refine ⟨h.toClosed.push _,fun u hu => ?_⟩
  have zero : L.classOf (L.delta u) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,rfl⟩
  have v := hu.push T.backward
  have e : E.classOf (T.backward.pushZ (L.delta u)) = 0 :=
    (congrArg T.backward.pushH zero).trans (map_zero _)
  have w := Orthogonal.push T h.toClosed v (h.exact_orthogonal _ v e)
  rw [T.cancel] at w
  exact w


end LeanK6.Divisibility.GeneralForms
end
