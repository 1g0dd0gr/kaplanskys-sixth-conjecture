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

public import LeanK6.Moduli.MarkedSpheres.RootArrows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

def Pos (z : ℂ) : Prop := ∃ a : ℝ, 0 < a ∧ z = (a : ℂ)

theorem Pos.ne {z : ℂ} (h : Pos z) : z ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact Complex.ofReal_ne_zero.mpr ha.ne'

theorem Pos.pown {z : ℂ} (h : Pos z) (r : ℕ) : Pos (z^r) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a^r,pow_pos ha _,(Complex.ofReal_pow a r).symm⟩

theorem Pos.div {z w : ℂ} (h : Pos z) (g : Pos w) : Pos (z/w) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a/b,div_pos ha hb,(Complex.ofReal_div _ _).symm⟩

theorem Pos.unique {z w : ℂ} (h : Pos z) (g : Pos w) (e : z^r = w^r) : z = w := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_inj] at e
  exact congrArg Complex.ofReal ((pow_left_inj₀ ha.le hb.le (NeZero.ne r)).mp e)

theorem closed {Y : Type*} {u : Filter Y} {f : Y → ℂ} {a : ℂ}
    (h : Tendsto f u (𝓝 a)) (e : ∃ᶠ y in u, Pos (f y)) :
    0 ≤ a.re ∧ a.im = 0 := by
  have c : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  refine c.mem_of_frequently_of_tendsto (e.mono fun y hy => ?_) h
  obtain ⟨b,hb,g⟩ := hy
  rw [g]
  exact ⟨hb.le,rfl⟩

theorem Pos.at_limit {Y : Type*} {u : Filter Y} {f : Y → ℂ} {a : ℂ}
    (h : Tendsto f u (𝓝 a)) (e : ∃ᶠ y in u, Pos (f y)) (ha : a ≠ 0) : Pos a := by
  obtain ⟨d,g⟩ := closed h e
  have q : a = a.re := Complex.ext rfl g
  exact ⟨a.re,lt_of_le_of_ne d (fun t => ha (by rw [q,← t,Complex.ofReal_zero])),q⟩

omit [NeZero r] in
theorem positive {u : Roots m r} (hu : Positive u) {i j : Fin m} (e : i ≠ j) :
    Pos (u.w i j) := by
  have h : 0 < (u.w i j).re ∧ (u.w i j).im = 0 := by
    rcases e.lt_or_gt with a|a
    · exact hu i j a
    rw [u.symm i j]
    exact hu j i a
  exact ⟨_,h.1,Complex.ext rfl h.2⟩

theorem smooth_locus (C : Tree m) (u : Roots m r) : u.toStable ∈ C.vicinity := by
  apply Tree.mem_vicinity.mpr
  intro i j _ k _
  exact OnePoint.coe_ne_infty _

def direction (r : ℕ) [NeZero r] (A : Distance m) := Tree.orientationRoot r A.a A.b

theorem direction_ne (A : Distance m) : direction r A ≠ 0 := Tree.orientation_ne _ _ _

theorem in_tangent {x : Stable m r} (hx : x ∈ chamber m r)
    {A B : Distance m} (h : A.Same B (forget x)) :
    Pos ((direction r B / direction r A) * A.quotientRoot B x) := by
  have k : A.Inside B (forget x) := Eq.subset h
  refine Pos.at_limit (k.limit.const_mul _) ((chamber_frequently hx).mono fun u hu => ?_)
    (mul_ne_zero (div_ne_zero (direction_ne _) (direction_ne _)) h.nonzero)
  change Pos (_ * ((direction r A * u.w A.a A.b) / (direction r B * u.w B.a B.b)))
  rw [mul_div_assoc',← mul_assoc,div_mul_cancel₀ _ (direction_ne A),
    mul_div_mul_left _ _ (direction_ne B)]
  exact (positive hu A.ne).div (positive hu B.ne)

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
