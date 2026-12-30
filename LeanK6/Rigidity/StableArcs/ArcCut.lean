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

public import LeanK6.Moduli.RootStacks.Ratios.RatioLaw
public import LeanK6.Moduli.RootStacks.Ratios.Charts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]


structure Pattern (m : ℕ) where
  near : Fin m → Prop
  u : Fin m
  v : Fin m
  b : Fin m
  left : near u
  right : near v
  far : ¬ near b
  distinct : u ≠ v

namespace Pattern
variable (P : Pattern m)

def block : Cluster m := univ.filter P.near

@[simp] theorem in_block : i ∈ P.block ↔ P.near i := by simp [block]

theorem proper : P.block ≠ univ :=
  fun h => P.far (P.in_block.mp (h.symm ▸ mem_univ P.b))

include P in
theorem enough : 2 ≤ m := by
  have h : 1 < P.block.card :=
    one_lt_card.mpr ⟨_,P.in_block.mpr P.left,_,P.in_block.mpr P.right,P.distinct⟩
  exact le_trans h (by simpa using card_le_univ P.block)

def slot (i : Fin m) : ℂ := if P.near i then 0 else (i.val : ℂ) + 1

theorem slot_ne (h : i ≠ j) (h' : ¬ (P.near i ∧ P.near j)) : P.slot i ≠ P.slot j := by
  have e (a : Fin m) : (a.val : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a.val
  by_cases g : P.near i <;> by_cases l : P.near j
  · exact (h' ⟨g,l⟩).elim
  · simpa only [slot,ite_eq_left g,ite_eq_right l] using! (e j).symm
  · simpa only [slot,ite_eq_right g,ite_eq_left l] using! e i
  · simp only [slot,ite_eq_right g,ite_eq_right l,ne_eq,add_left_inj]
    exact fun a => h (Fin.ext (Nat.cast_injective (R := ℂ) a))

def shape (S : Cluster m) (i : Fin m) : ℂ :=
  if S = univ then P.slot i else (i.val : ℂ)

theorem child_ne (h : i ≠ j) : P.shape P.block i ≠ P.shape P.block j := by
  simp only [shape,ite_eq_right P.proper]
  exact fun a => h (Fin.ext (Nat.cast_injective (R := ℂ) a))

def chart : Tree m where
  vertices := {P.block,univ}
  point := P.shape
  stable := by
    intro S h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,P.in_block.mpr P.left,_,P.in_block.mpr P.right,P.child_ne P.distinct⟩
    · refine ⟨P.u,mem_univ _,P.b,mem_univ _,?_⟩
      simp only [shape,ite_true]
      exact P.slot_ne (fun h => P.far (h ▸ P.left)) (fun h => P.far h.2)
  separates := by
    intro i j h
    by_cases g : P.near i ∧ P.near j
    · exact ⟨P.block,by simp,P.in_block.mpr g.1,P.in_block.mpr g.2,P.child_ne h⟩
    · exact ⟨univ,by simp,mem_univ _,mem_univ _,by simpa only [shape,ite_true] using! P.slot_ne h g⟩
  nested := by
    intro S T u v _ _ _
    simp only [mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp
  constant := by
    intro S T u v h i j hi hj
    simp only [mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · exact False.elim (h.2 (Subset.refl _))
    · simp only [shape,ite_true,slot,ite_eq_left (P.in_block.mp hi),
        ite_eq_left (P.in_block.mp hj)]
    · exact False.elim (h.2 (subset_univ _))
    · exact False.elim (h.2 (Subset.refl _))

def seam : P.chart.Node := ⟨⟨P.block,by simp [chart]⟩,P.proper⟩

theorem only (V : P.chart.Node) : V = P.seam := by
  have h := V.val.property
  simp only [chart,mem_insert,mem_singleton] at h
  exact Subtype.ext (Subtype.ext (h.resolve_right V.property))

theorem joined (h : i ≠ j) (hi : P.near i) (hj : P.near j) :
    P.chart.join i j ⊆ P.block :=
  (P.chart.fork h).le P.seam.val.property (P.in_block.mpr hi) (P.in_block.mpr hj)

theorem axis_far (A : Axis P.seam) : ¬ P.near A.k :=
  fun h => (P.chart.parent_above P.seam).2
    (A.above.le P.seam.val.property A.below.left (P.in_block.mpr h))

def basis (z : Option (Fin m)) := P.chart.marking P.enough z

theorem basis_near (k : Fin m) :
    P.near k ↔ P.near (P.basis (some k)).a ∧ P.near (P.basis (some k)).b := by
  let V := P.chart.leaf P.enough k
  constructor
  · intro hk
    have h : V.val ⊆ P.seam.val.val :=
      P.chart.leaf_le P.enough (V := P.seam.val) (P.in_block.mpr hk)
    exact ⟨P.in_block.mp (h (anchors V).left),P.in_block.mp (h (anchors V).right)⟩
  · rintro ⟨h,g⟩
    exact P.in_block.mp ((anchors V).le P.seam.val.property (P.in_block.mpr h)
      (P.in_block.mpr g) (P.chart.mem_leaf P.enough k))

theorem basis_far : ¬ (P.near (P.basis none).a ∧ P.near (P.basis none).b) := by
  rintro ⟨h,g⟩
  exact P.far (P.in_block.mp ((anchors (P.chart.top P.enough)).le P.seam.val.property
    (P.in_block.mpr h) (P.in_block.mpr g) (mem_univ P.b)))

end Pattern

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
