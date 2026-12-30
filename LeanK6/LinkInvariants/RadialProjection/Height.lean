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

public import LeanK6.LinkInvariants.Annulus.Count

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

def Zone (P : Leg m → ℝ → E3) (A : Leg m) (y : ℝ) : Prop :=
  y ∈ Ioo (P A (-(1/4)) 1) (P A (1/4) 1)

def pick (P : Leg m → ℝ → E3) (A : Leg m) := invFunOn (fun s => P A s 1) band

def atY (P : Leg m → ℝ → E3) (A : Leg m) (y : ℝ) := P A (pick P A y)

structure Rising (P : Leg m → ℝ → E3) : Prop where
  continuous : ∀ A, Continuous (P A)
  mono : ∀ A, StrictMonoOn (fun s => P A s 1) band

theorem rising_arc (h : Thin b ε es) : Rising (arc b ε) :=
  ⟨fun A => (smooth_arc h.smooth ε A).continuous,arc_mono h⟩

theorem left_end : (-(1/4) : ℝ) ∈ band := by norm_num [band]
theorem right_end : (1/4 : ℝ) ∈ band := by norm_num [band]

namespace Rising

theorem inside (h : Rising P) (A : Leg m) (hs : s ∈ core) : Zone P A (P A s 1) :=
  ⟨h.mono A left_end (Ioo_subset_Icc_self hs) hs.1,h.mono A (Ioo_subset_Icc_self hs) right_end hs.2⟩

theorem at_unique (h : Rising P) (A : Leg m) (hs : s ∈ band) : pick P A (P A s 1) = s :=
  (h.mono A).injOn.leftInvOn_invFunOn hs

theorem present (h : Rising P) (a : Zone P A y) :
    pick P A y ∈ core ∧ atY P A y 1 = y := by
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Ioo (show (-(1/4) : ℝ) ≤ 1/4 by norm_num)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (h.continuous A)).continuousOn a
  change pick P A (P A s 1) ∈ core ∧ P A (pick P A (P A s 1)) 1 = P A s 1
  rw [h.at_unique A (Ioo_subset_Icc_self hs)]
  exact ⟨hs,rfl⟩

theorem eq (h : Rising P) (A : Leg m) (hs : s ∈ band) (e : P A s 1 = y) :
    atY P A y = P A s := by rw [atY,← e,h.at_unique A hs]

theorem pick_lt (h : Rising P) (a : Zone P A y) (c : Zone P A z) (p : y < z) :
    pick P A y < pick P A z :=
  ((h.mono A).lt_iff_lt (Ioo_subset_Icc_self (h.present a).1)
    (Ioo_subset_Icc_self (h.present c).1)).mp
      ((h.present a).2.trans_lt (p.trans_eq (h.present c).2.symm))

end Rising

end LeanK6.Divisibility.Radial
end

