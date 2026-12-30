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

public import LeanK6.Moduli.Stacks.GeneralForms.Periods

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

variable {A B D : Orbifold.Atlas}

open scoped unitInterval
variable {ι : Type*} (C : ι → Neighborhood A) (E : LocalSystem A.Orb) (b : E.Z)

inductive Integral : ∀ {x y : A.Orb}, (x ⟶ y) → E.fiber x → Prop
  | jump {x y : A.Obj} (g : x ⟶ y) : Integral (A.jump g) 0
  | curve (i : ι) (γ : ℝ → (C i).V) (a d : ℝ) (h : ContDiff ℝ 1 γ)
      (w : MapsTo γ (Set.uIcc a d) (C i).U) :
      Integral ((C i).plot.edge (γ a) (γ d)) ((C i).plot.period E b γ a d)
  | join {x y z : A.Orb} {p : x ⟶ y} {q : y ⟶ z} {u : E.fiber x} {v : E.fiber y} :
      Integral p u → Integral q v → Integral (p ≫ q) (u + E.T p v)

def Computed {x y : A.Orb} (p : x ⟶ y) : Prop := ∃ t, Integral C E b p t

namespace Computed

variable {C E b}

theorem jump {x y : A.Obj} (g : x ⟶ y) : Computed C E b (A.jump g) :=
  ⟨0,.jump g⟩

theorem comp {x y z : A.Orb} {p : x ⟶ y} {q : y ⟶ z}
    (h : Computed C E b p) (k : Computed C E b q) : Computed C E b (p ≫ q) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨_,.join hu hv⟩

end Computed

theorem compute_edge (i : ι) (x : (C i).V) (hx : x ∈ (C i).U) (y : (C i).V)
    (hy : y ∈ (C i).U) : Computed C E b ((C i).plot.edge x y) := by
  let γ := fun t : ℝ => (1-t) • x + t • y
  have h : ContDiff ℝ 1 γ := by unfold γ; fun_prop
  have w : MapsTo γ (Set.uIcc 0 1) (C i).U := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t ht => (C i).convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have k : Computed C E b ((C i).plot.edge (γ 0) (γ 1)) := ⟨_,.curve i γ 0 1 h w⟩
  have a : γ 0 = x := by simp [γ]
  have d : γ 1 = y := by simp [γ]
  exact (congrArg₂ (fun u v => Computed C E b ((C i).plot.edge u v)) a d).mp k

theorem Integral.value {x y : A.Orb} {p : x ⟶ y} {t : E.fiber x}
    (h : Integral C E b p t) (hb : Closed C b) : t = b.val x y p := by
  induction h with
  | jump g => exact (hb.normalized g).symm
  | curve i γ a d h w => exact (C i).period_eq E b γ a d (hb.smooth i) h w
  | join _ _ hu hv => rw [b.property,hu,hv]


end LeanK6.Divisibility.GeneralForms
end
