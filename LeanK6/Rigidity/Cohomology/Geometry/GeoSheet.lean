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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoSort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Convex representatives of the sheets covering the unordered space.
A weakly increasing real tuple records equal-real-part blocks. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}


abbrev Sheet (m : ℕ) := Fin m →o ℝ

namespace Sheet

variable (c : Sheet m)
def coord (i j : Fin m) : ℂ →L[ℝ] ℝ :=
  if c i = c j then Complex.imCLM else Complex.reCLM

def raw : Set (Fin m → ℂ) := {z | ∀ i j, i < j →
  coord c i j (z i) < coord c i j (z j)}

def area : Set (Conf m) := Subtype.val ⁻¹' raw c

theorem open_raw : IsOpen (raw c) := by
  simp only [raw,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt
      ((coord c i j).continuous.comp (continuous_apply i))
      ((coord c i j).continuous.comp (continuous_apply j))

theorem open_area : IsOpen (area c) := (open_raw c).preimage continuous_subtype_val

theorem convex : Convex ℝ (raw c) := by
  intro x hx y hy a b ha hb he i j hij
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  rcases lt_or_eq_of_le ha with h | h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i j hij) h)
      (mul_le_mul_of_nonneg_left (hy i j hij).le hb)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i j hij).le ha)
      (mul_lt_mul_of_pos_left (hy i j hij) (by linarith))

theorem raw_conf : raw c ⊆ configurations m := by
  intro z hz i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((hz i j h).ne (congrArg _ e)).elim
  · exact h
  · exact ((hz j i h).ne (congrArg _ e.symm)).elim

theorem origin_mem : origin m ∈ area c := by
  intro i j hij
  unfold coord
  split <;> exact Nat.cast_lt (α:=ℝ) |>.mpr hij

variable {c} {x : Conf m} {i j : Fin m}

theorem re (hx : x ∈ area c) (hij : c i < c j) : (x.val i).re < (x.val j).re := by
  have h := hx i j (lt_of_not_ge fun hi => hij.not_ge (c.monotone hi))
  rw [coord,ite_eq_right hij.ne] at h
  exact h

theorem im (hx : x ∈ area c) (hi : i < j) (hij : c i = c j) :
    (x.val i).im < (x.val j).im := by
  have h := hx i j hi
  rw [coord,ite_eq_left hij] at h
  exact h

theorem of_order
    (hr : ∀ i j, c i < c j → (x.val i).re < (x.val j).re)
    (hi : ∀ i j, i < j → c i = c j → (x.val i).im < (x.val j).im) : x ∈ area c := by
  intro i j hij
  rcases (c.monotone hij.le).eq_or_lt with h | h
  · rw [coord,ite_eq_left h]
    exact hi i j hij h
  · rw [coord,ite_eq_right h.ne]
    exact hr i j h

theorem rank_preserves (hx : x ∈ area c) : c ∘ (rank x) = (c : Fin m → ℝ) := by
  refine Tuple.unique_monotone (τ := 1) ?_ c.monotone
  intro i j hij
  apply le_of_not_gt
  intro h
  have he := (rank_lt x (rank x j) (rank x i)).mpr (.inl (re hx h))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
  exact he.not_ge hij

theorem unique (hx : x ∈ area c) {σ : Perm m} (hy : permute σ x ∈ area c) :
    σ = 1 := by
  have h : ∀ i, c (σ i) = c i := by
    intro i
    have he := rank_preserves hy
    rw [rank_permute] at he
    have ht := congrFun he ((rank x).symm (σ i))
    simp [Function.comp_apply] at ht
    have hu := congrFun (rank_preserves hx) ((rank x).symm (σ i))
    simpa [Function.comp_apply] using hu.trans ht.symm
  have hs : StrictMono σ := by
    intro i j hij
    rcases (c.monotone hij.le).eq_or_lt with h₁ | h₁
    · apply lt_of_le_of_ne _ (σ.injective.ne hij.ne)
      exact le_of_not_gt fun hg => (im hx hg (by rw [h,h,h₁])).not_ge (im hy hij h₁).le
    · exact lt_of_not_ge fun hg => h₁.not_ge (by simpa only [h] using c.monotone hg)
  exact Equiv.ext (congrFun ((hs.range_inj strictMono_id).mp (by
    rw [Set.range_id,σ.surjective.range_eq])))

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
