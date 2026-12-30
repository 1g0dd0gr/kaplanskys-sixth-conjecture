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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoSwap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Inversion sets are indexed by pairs of labels. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}


def desc (σ : Perm m) (a : Edge m) := σ a.r < σ a.l

theorem no_desc (σ : Perm m) (h : ¬∃ a, desc σ a) : σ = 1 := by
  have hs : StrictMono σ := by
    cases m with
    | zero => exact fun i => Fin.elim0 i
    | succ m =>
      refine Fin.strictMono_iff_lt_succ.mpr ?_
      intro i
      let a : Edge (m+1) := ⟨i.val,Nat.succ_lt_succ i.isLt⟩
      exact lt_of_le_of_ne (not_lt.mp (fun hh => h ⟨a,hh⟩)) (σ.injective.ne a.ne)
  exact Equiv.ext (congrFun ((hs.range_inj_of_wellFoundedLT strictMono_id).mp (by
    rw [Set.range_id,σ.surjective.range_eq])))

def inversions (σ : Perm m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ σ.symm p.2 < σ.symm p.1)

@[simp] theorem mem_invset (σ : Perm m) (p : Fin m × Fin m) :
    p ∈ inversions σ ↔ p.1 < p.2 ∧ σ.symm p.2 < σ.symm p.1 := by
  simp [inversions]

@[simp] theorem change_inv (σ : Perm m) (a : Edge m) (u : Fin m) :
    (σ*a.s).symm u = a.s (σ.symm u) := rfl

theorem drop (σ : Perm m) (a : Edge m) (hd : desc σ a) :
    (inversions (σ*a.s)).card < (inversions σ).card := by
  apply Finset.card_lt_card
  have hs : inversions (σ*a.s) ⊆ inversions σ := by
    intro p hp
    rw [mem_invset,change_inv,change_inv] at hp
    refine (mem_invset _ _).mpr ⟨hp.1,?_⟩
    rcases a.opposite hp.2 with h | ⟨hl,hr⟩
    · exact h
    · have := hp.1
      unfold desc at hd
      rw [← σ.symm_apply_eq.mp hl,← σ.symm_apply_eq.mp hr] at hd
      exact (this.not_ge hd.le).elim
  refine (Finset.ssubset_iff_of_subset hs).mpr ⟨(σ a.r,σ a.l),?_,?_⟩
  · simpa only [mem_invset,Equiv.symm_apply_apply,desc] using And.intro hd a.lt
  · simp [a.lt.not_gt]

theorem desc_of_le {x y : Perm m} (h : inversions x ⊆ inversions y)
    {a : Edge m} (hd : desc (x⁻¹*y) a) : desc y a := by
  change x.symm (y a.r) < x.symm (y a.l) at hd
  apply lt_of_le_of_ne _ (y.injective.ne a.ne.symm)
  apply le_of_not_gt
  intro hn
  have bad := h (show (y a.l,y a.r) ∈ inversions x from (mem_invset _ _).mpr ⟨hn,hd⟩)
  simp [a.lt.not_gt] at bad

theorem le_after {x y : Perm m} (h : inversions x ⊆ inversions y)
    {a : Edge m} (hd : desc (x⁻¹*y) a) : inversions x ⊆ inversions (y*a.s) := by
  intro p hp
  have hy := (mem_invset _ _).mp (h hp)
  refine (mem_invset _ _).mpr ⟨hy.1, a.ordered hy.2 ?_⟩
  rintro ⟨hr,hl⟩
  change x.symm (y a.r) < x.symm (y a.l) at hd
  rw [← y.symm_apply_eq.mp hl,← y.symm_apply_eq.mp hr] at hd
  exact hd.not_gt ((mem_invset _ _).mp hp).2

end LeanK6.PeriodMaps.Sphere.Geo
