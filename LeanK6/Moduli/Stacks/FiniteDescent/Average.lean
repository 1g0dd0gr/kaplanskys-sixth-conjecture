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

public import LeanK6.Moduli.Stacks.FiniteDescent.Affine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

variable {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] {F : Y ⥤ X}

namespace Primitive

variable {E : LocalSystem X} {b : E.Z} {H : (E.pull F).Z}
    (w : Primitive (F:=F) E b H) (s : Sheets F)

def average (x : X) : E.fiber x :=
  (Fintype.card s.I : ℂ)⁻¹ • ∑ i, w.value (s.meet x i)

def adjust : E.Z := b - E.delta (w.average s)

theorem represents : E.classOf (w.adjust s) = E.classOf b := by
  have h : E.classOf (E.delta (w.average s)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [adjust,map_sub,h,sub_zero]

theorem evaluate {x y : X} (p : x ⟶ y) (a : E.fiber x)
    (σ : Equiv.Perm s.I) (h : ∀ i, ∃ v : s.tip x i ⟶ s.tip y (σ i),
      s.meet x i ≫ F.map v = p ≫ s.meet y (σ i) ∧ E.T (s.meet x i) (H.val _ _ v) = a) :
    (w.adjust s).val x y p = a := by
  have k (i : s.I) : w.value (s.meet x i) = b.val _ _ p - a +
      E.T p (w.value (s.meet y (σ i))) := by
    obtain ⟨v,e,d⟩ := h i
    have g := w.along p v _ _ e
    rw [d] at g
    rw [← add_sub_right_comm,eq_sub_of_add_eq g]
  have hn : (Fintype.card s.I : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=s.I)).ne'
  have g : w.average s x = b.val _ _ p - a + E.T p (w.average s y) := by
    unfold average
    rw [← Equiv.sum_comp σ (fun i => w.value (s.meet y i))]
    simp only [k,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_add,
      ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn,map_smul,map_sum]
  change b.val _ _ p - (w.average s x - E.T p (w.average s y)) = a
  rw [g,add_sub_cancel_right,sub_sub_cancel]

end Primitive

end LeanK6.Divisibility.FiniteDescent
end

