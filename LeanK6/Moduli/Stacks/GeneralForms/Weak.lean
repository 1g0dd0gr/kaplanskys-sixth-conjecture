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

public import LeanK6.Moduli.Stacks.GeneralForms.Energy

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

variable (C : I → Neighborhood A) {E : LocalSystem A.Orb}

structure Closed (b : E.Z) : Prop where
  normalized : Normalized E b
  smooth : ∀ i, (C i).Smooth E b

theorem Closed.sub {b c : E.Z} (hb : Closed C b) (hc : Closed C c) : Closed C (b-c) := by
  refine ⟨?_,fun i => (hb.smooth i).sub (hc.smooth i)⟩
  intro x y g
  change b.val _ _ (A.jump g) - c.val _ _ (A.jump g) = 0
  rw [hb.normalized,hc.normalized,sub_zero]

variable [Fintype I] (D : ∀ i, Density (C i) E)

def Pairing (b c : E.Z) : ℝ := ∑ i, (D i).integral b c

def Orthogonal (b c : E.Z) : Prop :=
  (∀ i, (D i).FinitePair b c) ∧ Pairing C D b c = 0

structure WeakHarmonic (b : E.Z) : Prop extends Closed C b where
  harmonic : ∀ u : ∀ x, E.fiber x, Closed C (E.delta u) → Orthogonal C D b (E.delta u)

namespace WeakHarmonic

variable {C D}

theorem exact_orthogonal {b : E.Z} (h : WeakHarmonic C D b)
    (k : E.Z) (hk : Closed C k) (e : E.classOf k = 0) : Orthogonal C D b k := by
  obtain ⟨u,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
  exact h.harmonic u hk

theorem unique (cover : ∀ x, ∃ i, x ∈ (C i).O) {b c : E.Z}
    (hb : WeakHarmonic C D b) (hc : WeakHarmonic C D c) (eq : E.classOf b = E.classOf c) :
    b = c := by
  have h := Closed.sub C hb.toClosed hc.toClosed
  have z : E.classOf (b-c) = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨ub,hb₀⟩ := hb.exact_orthogonal _ h z
  obtain ⟨uc,hc₀⟩ := hc.exact_orthogonal _ h z
  have e (i : I) := (D i).subtract b c (b-c) (hb.smooth i) (hc.smooth i) (ub i) (uc i)
  have total : ∑ i, (D i).integral (b-c) (b-c) = 0 := by
    simp_rw [fun i => (e i).2]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hb₀.trans hc₀.symm)
  have zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => (D i).pos (b-c))).mp total
  apply sub_eq_zero.mp
  exact (forms_detect C cover E _ h.normalized (fun i => (h.smooth i).regular)).mp
    (fun i => (D i).vanishing _ (h.smooth i) (e i).1 (zero i (Finset.mem_univ i)))

end WeakHarmonic


end LeanK6.Divisibility.GeneralForms
end
