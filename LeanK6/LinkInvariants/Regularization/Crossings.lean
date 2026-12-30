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

public import LeanK6.LinkInvariants.Regularization.Separation
public import LeanK6.LinkInvariants.Embeddings.Polygon

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial Set Function Filter Topology

variable {C : Type*} {n : ℕ} [NeZero n] {v : C → Fin n → E3}
  {ε r b s t : ℝ} {i j : C}

def Distinct (i j : C) (s t : ℝ) : Prop := ¬(i = j ∧ ∃ k : ℤ, s = t + k)

theorem Distinct.symm (h : Distinct i j s t) : Distinct j i t s := by
  rintro ⟨rfl,k,hk⟩
  exact h ⟨rfl, -k, by rw [Int.cast_neg, hk]; ring⟩

def Crossing (f : C → ℝ → E3) (i j : C) (s t : ℝ) : Prop :=
  Distinct i j s t ∧ plane (f i s) = plane (f j t)

structure Rounding (v : C → Fin n → E3) (ε : ℝ) : Prop where
  polygon : Polygon v
  disks : ∃ b, Isolated v ε b

theorem Isolated.narrow (h : Isolated v r b) (he : ε ∈ Ioc (0 : ℝ) r) :
    Isolated v ε b :=
  ⟨⟨he.1, he.2.trans h.width.2⟩, h.pos,
    fun i a x ha hx => h.near i a x ⟨ha.1, ha.2.trans he.2⟩ (hx.trans he.2),
    fun i j hij a y ha => h.far i j hij a y ⟨ha.1, ha.2.trans he.2⟩⟩

theorem eventually_rounding [Finite C] (p : Polygon v) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Rounding v ε := by
  obtain ⟨r,b,h⟩ := exists_isolated (v := v) p.regular p.count
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds h.width.1)] with ε he hr
  exact ⟨p, b, h.narrow ⟨he, le_of_lt hr⟩⟩

theorem rounded_at (v : C → Fin n → E3) (i : C) (ε t : ℝ) :
    curve (v i) ε t = arc v (i, vertexIndex n (center n t)) ε (offset n t) := rfl

namespace Rounding

variable (h : Rounding v ε)

include h

theorem width : Width ε := h.disks.choose_spec.width

theorem regular (i : C) : RegularDirection (deriv (curve (v i) ε)) :=
  regular_direction (h.polygon.projected i) h.width

theorem far {a : ℝ} (ha : a ∈ Icc 0 ε) (hd : Distinct i j s t)
    (he : plane (curve (v i) a s) = plane (curve (v j) a t)) : ε < |offset n s| := by
  by_contra! hx
  rw [rounded_at, rounded_at] at he
  obtain ⟨hi,hy⟩ := h.disks.choose_spec.injective (v := v) h.polygon.regular
    h.polygon.count ha hx (offset_bound n t) he
  apply hd
  apply h.polygon.embedded i j s t
  dsimp only
  rw [← curve_zero, ← curve_zero, rounded_at, rounded_at, hi, hy]

theorem straight (hc : Crossing (fun i => polygonFin (v i)) i j s t) :
    curve (v i) ε =ᶠ[𝓝 s] polygonFin (v i) ∧ curve (v j) ε =ᶠ[𝓝 t] polygonFin (v j) := by
  have he := hc.2
  dsimp only at he
  rw [← curve_zero, ← curve_zero] at he
  exact ⟨curve_unchanged _ h.width (h.far ⟨le_rfl,h.width.1.le⟩ hc.1 he),
    curve_unchanged _ h.width (h.far ⟨le_rfl,h.width.1.le⟩ hc.1.symm he.symm)⟩

theorem crossing_iff :
    Crossing (fun i => curve (v i) ε) i j s t ↔ Crossing (fun i => polygonFin (v i)) i j s t := by
  constructor
  · rintro ⟨hd,he⟩
    have h₁ := curve_unchanged (v i) h.width (h.far ⟨h.width.1.le,le_rfl⟩ hd he)
    have h₂ := curve_unchanged (v j) h.width (h.far ⟨h.width.1.le,le_rfl⟩ hd.symm he.symm)
    exact ⟨hd, by dsimp only; rw [← h₁.eq_of_nhds, ← h₂.eq_of_nhds]; exact he⟩
  · intro hc
    obtain ⟨h₁,h₂⟩ := h.straight hc
    exact ⟨hc.1, by dsimp only; rw [h₁.eq_of_nhds, h₂.eq_of_nhds]; exact hc.2⟩

theorem plane_eq_iff :
    plane (curve (v i) ε s) = plane (curve (v j) ε t) ↔
    plane (polygonFin (v i) s) = plane (polygonFin (v j) t) := by
  by_cases hd : Distinct i j s t
  · exact ⟨fun he => (h.crossing_iff.mp ⟨hd,he⟩).2, fun he => (h.crossing_iff.mpr ⟨hd,he⟩).2⟩
  · obtain ⟨rfl, k, rfl⟩ := not_not.mp hd
    rw [periodic_add_int (periodic_curve _ _), periodic_add_int (periodic_polygonFin _)]
    exact iff_of_true rfl rfl

theorem embedded : Embedded (fun i => curve (v i) ε) := by
  intro i j s t he
  by_contra hd
  have hc := h.crossing_iff.mp (show Crossing (fun i => curve (v i) ε) i j s t from
    ⟨hd,congrArg plane he⟩)
  obtain ⟨h₁,h₂⟩ := h.straight hc
  exact hd (h.polygon.embedded i j s t (h₁.eq_of_nhds.symm.trans (he.trans h₂.eq_of_nhds)))

end Rounding
end LeanK6.Divisibility.Regularization
