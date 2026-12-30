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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationCongruence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

theorem Cell.mono (c : Cell F G) (p : A ⟶ space X) :
    Monotone (c.ideal p) := fun _ _ e => Ideal.map_mono e

theorem Cell.directed {ι : Type*} [Nonempty ι] (c : Cell F G) (I : ι → Ideal X.unop)
    (d : Directed (· ≤ ·) I) (h : c.gap ∈ c.ideal p (⨆ i, I i)) :
    ∃ i, c.gap ∈ c.ideal p (I i) := by
  unfold Cell.ideal at h
  rw [Ideal.map_iSup] at h
  exact (Submodule.mem_iSup_of_directed (fun i => c.ideal p (I i))
    (by
      intro i j
      obtain ⟨k,u,v⟩ := d i j
      exact ⟨k,c.mono p u,c.mono p v⟩)).mp h

variable [CompactSpace A.left]

theorem finite_cells (k : Parallel F G) :
    ∃ J : Finset (Cell F G), ∀ a, ∃ c ∈ J, a ∈ Set.range c.u.left := by
  obtain ⟨J,h⟩ := isCompact_univ.elim_finite_subcover
    (fun c : Cell F G => Set.range c.u.left)
    (fun c => c.u.left.isOpenMap.isOpen_range)
    (fun a _ => Set.mem_iUnion.mpr (k.cover a))
  refine ⟨J,?_⟩
  intro a
  obtain ⟨c,r,l⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ a))
  exact ⟨c,r,l⟩

theorem Congruent.finite {ι : Type*} [Nonempty ι] (k : Parallel F G) (I : ι → Ideal X.unop)
    (d : Directed (· ≤ ·) I) (h : Congruent p F G (⨆ i, I i)) :
    ∃ i, Congruent p F G (I i) := by
  obtain ⟨J,q⟩ := finite_cells k
  choose f hf using fun c : J => c.val.directed I d (h.cell k c.val)
  obtain ⟨i,w⟩ := d.finite_le f
  refine ⟨i,congruent_of_cells k (J : Set (Cell F G)) q ?_⟩
  intro c hc
  exact c.mono p (w ⟨c,hc⟩) (hf ⟨c,hc⟩)

theorem maximal_failure (p : A ⟶ space X) (k : Parallel F G) (ne : F ≠ G) :
    ∃ I : Ideal X.unop, Maximal (fun J => ¬ Congruent p F G J) I := by
  let s : Set (Ideal X.unop) := {I | ¬ Congruent p F G I}
  have h : ⊥ ∈ s := fun t => ne (Congruent.bot t)
  suffices a : ∀ J ⊆ s, IsChain (· ≤ ·) J → ∀ y ∈ J, ∃ x ∈ s, ∀ z ∈ J, z ≤ x by
    obtain ⟨x,_,e⟩ := zorn_le_nonempty₀ s a ⊥ h
    exact ⟨x,e⟩
  intro J q j y hy
  have : Nonempty J := ⟨⟨y,hy⟩⟩
  have d : Directed (· ≤ ·) (fun i : J => i.val) := by
    intro a b
    obtain ⟨z,hz,l,r⟩ := j.directedOn a.val a.property b.val b.property
    exact ⟨⟨z,hz⟩,l,r⟩
  refine ⟨⨆ i : J, i.val,?_,fun z hz => le_iSup (fun i : J => i.val) ⟨z,hz⟩⟩
  intro u
  obtain ⟨i,t⟩ := Congruent.finite k _ d u
  exact q i.property t

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
