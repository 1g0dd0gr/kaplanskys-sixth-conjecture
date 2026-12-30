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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationQuotient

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

def good (F G : A ⟶ line S) := {a : A.left | ∃ c : Cell F G,
    c.gap = 0 ∧ a ∈ Set.range c.u.left}

theorem open_good (F G : A ⟶ line S) : IsOpen (good F G) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro a ⟨c,h,l⟩
  exact ⟨_,fun _ r => ⟨c,h,r⟩,c.u.left.isOpenMap.isOpen_range,l⟩

include p in
theorem exists_bad (h : Parallel F G) (w : F ≠ G) :
    Set.Nonempty (good F G)ᶜ := by
  by_contra! k
  have g : ∀ a, ∃ c ∈ {c : Cell F G | c.gap = 0}, a ∈ Set.range c.u.left := by
    intro a
    change a ∈ good F G
    by_contra q
    exact Set.notMem_empty a (k ▸ (show a ∈ (good F G)ᶜ from q))
  apply w
  apply Congruent.bot (p:=p)
  apply congruent_of_cells h _ g
  intro c hc
  rw [show c.gap = 0 from hc]
  exact zero_mem _

variable (p) in
theorem bad_at_closed [IsLocalRing X.unop] [IsProper p.left] (h : Parallel F G) (w : F ≠ G) :
    ∃ a ∉ good F G, p.left a = IsLocalRing.closedPoint X.unop := by
  obtain ⟨a,ha⟩ := exists_bad (p:=p) h w
  have e := p.left.isClosedMap _ (open_good F G).isClosed_compl
  exact (IsLocalRing.specializes_closedPoint (R:=X.unop) (p.left a)).mem_closed
    e ⟨a,ha,rfl⟩

theorem unit_on_open {r : Y.unop} (f : Z ⟶ Y)
    (h : Set.range (send f).left ⊆ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum Y.unop))) :
    IsUnit (f.unop.hom r) := by
  by_contra k
  obtain ⟨M,hM,u⟩ := Ideal.exists_le_maximal (Ideal.span {f.unop.hom r})
    (mt Ideal.span_singleton_eq_top.mp k)
  exact h ⟨(⟨M,hM.isPrime⟩ : PrimeSpectrum Z.unop),rfl⟩
    (u (Ideal.subset_span (Set.mem_singleton _)))

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
