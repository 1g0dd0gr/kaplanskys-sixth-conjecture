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

public import LeanK6.Moduli.Stacks.GeneralForms.Chart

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

namespace Inertia

def equivalent (A : Orbifold.Atlas) : Setoid A.Obj where
  r x y := Nonempty (x ⟶ y)
  iseqv := ⟨fun x => ⟨𝟙 x⟩,fun h => h.map Groupoid.inv,fun h k =>
    h.elim (fun g => k.map (g ≫ ·))⟩

def representative (A : Orbifold.Atlas) (x : A.Obj) : A.Obj :=
  (_root_.Quotient.mk (equivalent A) x).out

theorem same {x y : A.Obj} (g : x ⟶ y) : representative A x = representative A y :=
  congrArg _root_.Quotient.out (_root_.Quotient.sound (s := equivalent A) (a:=x) (b:=y) ⟨g⟩)

theorem exists_arrow (x : A.Obj) : Nonempty (x ⟶ representative A x) :=
  _root_.Quotient.exact ((_root_.Quotient.mk (equivalent A) x).out_eq.symm)

def precompose {x y : A.Obj} (g : x ⟶ y) (z : A.Obj) : (y ⟶ z) ≃ (x ⟶ z) where
  toFun f := g ≫ f
  invFun f := Groupoid.inv g ≫ f
  left_inv f := by dsimp only; rw [← Category.assoc,Groupoid.inv_comp,Category.id_comp]
  right_inv f := by dsimp only; rw [← Category.assoc,Groupoid.comp_inv,Category.id_comp]

variable [finite : ∀ x : A.Obj, Finite (x ⟶ x)]

abbrev arrows (x y : A.Obj) : Fintype (x ⟶ y) := by
  by_cases h : Nonempty (x ⟶ y)
  · haveI : Finite (x ⟶ y) := Finite.of_injective (precompose h.some y).symm
      (precompose h.some y).symm.injective
    exact Fintype.ofFinite _
  · haveI : IsEmpty (x ⟶ y) := not_nonempty_iff.mp h
    exact Fintype.ofIsEmpty

variable (E : LocalSystem A.Orb) (b : E.Z)

def mean (x z : A.Obj) : E.fiber (A.vertex x) :=
  letI := arrows (A:=A) x z
  (Fintype.card (x ⟶ z) : ℂ)⁻¹ • ∑ k : x ⟶ z, b.val _ _ (A.jump k)

theorem mean_comp {x y : A.Obj} (g : x ⟶ y) (z : A.Obj) (h : Nonempty (y ⟶ z)) :
    mean E b x z = b.val _ _ (A.jump g) + E.T (A.jump g) (mean E b y z) := by
  let := arrows (A:=A) x z
  let := arrows (A:=A) y z
  have hn : (Fintype.card (y ⟶ z) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr h).ne'
  have eq (k : y ⟶ z) : b.val _ _ (A.jump (precompose g z k)) =
      b.val _ _ (A.jump g) + E.T (A.jump g) (b.val _ _ (A.jump k)) := by
    change b.val _ _ (A.jump (g ≫ k)) = _
    rw [A.jump_comp,b.property]
  unfold mean
  rw [← Fintype.card_congr (precompose g z),← (precompose g z).sum_comp]
  simp only [eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_add,
    ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn,map_smul,map_sum]

def correction (x : A.Orb) : E.fiber x := mean E b (A.point x) (representative A (A.point x))

theorem correction_jump {x y : A.Obj} (g : x ⟶ y) :
    correction E b (A.vertex x) = b.val _ _ (A.jump g) + E.T (A.jump g) (correction E b (A.vertex y)) := by
  change mean E b x (representative A x) = _ + E.T _ (mean E b y (representative A y))
  rw [same g]
  exact mean_comp E b g _ (exists_arrow y)

def normalize : E.Z := b - E.delta (correction E b)

theorem kills : Normalized E (normalize E b) := by
  intro x y g
  change b.val _ _ (A.jump g) -
      (correction E b (A.vertex x) - E.T (A.jump g) (correction E b (A.vertex y))) = 0
  rw [correction_jump E b g,add_sub_cancel_right,sub_self]

theorem represents : E.classOf (normalize E b) = E.classOf b := by
  have h : E.classOf (E.delta (correction E b)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [normalize,map_sub,h,sub_zero]

theorem exists_normalized (a : E.H) :
    ∃ b : E.Z, Normalized E b ∧ E.classOf b = a := by
  obtain ⟨b,rfl⟩ := E.class_surjective a
  exact ⟨normalize E b,kills E b,represents E b⟩

theorem fixes (h : Normalized E b) : normalize E b = b := by
  have hc : correction E b = 0 := by
    funext x
    change mean E b (A.point x) (representative A (A.point x)) = 0
    unfold mean
    rw [Finset.sum_eq_zero (fun k _ => h k),smul_zero]
  rw [normalize,hc,map_zero,sub_zero]

theorem natural {L : LocalSystem A.Orb} (P : E.Flat L) :
    normalize L (P.pushZ b) = P.pushZ (normalize E b) := by
  have he (x : A.Orb) : correction L (P.pushZ b) x = P.app x (correction E b x) := by
    unfold correction mean
    rw [map_smul,map_sum]
    rfl
  apply Subtype.ext
  funext x y p
  change P.app x (b.val _ _ p) - (correction L (P.pushZ b) x - L.T p (correction L (P.pushZ b) y)) =
    P.app x (b.val _ _ p - (correction E b x - E.T p (correction E b y)))
  rw [he,he,map_sub,map_sub,P.natural]

end Inertia


end LeanK6.Divisibility.GeneralForms
end
