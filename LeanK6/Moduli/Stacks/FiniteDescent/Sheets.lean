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

public import LeanK6.Moduli.Stacks.FiniteDescent.Normal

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

structure Sheets (F : Y ⥤ X) where
  I : Type
  [finite : Fintype I]
  [populated : Nonempty I]
  tip : X → I → Y
  meet : ∀ x i, x ⟶ F.obj (tip x i)

attribute [instance] Sheets.finite Sheets.populated

namespace Sheets

variable (s : Sheets F) {x y z : X}

def Carries (p : x ⟶ y) : Prop :=
  ∀ i, ∃ j, ∃ u : s.tip x i ⟶ s.tip y j, s.meet x i ≫ F.map u = p ≫ s.meet y j

def Lifts : Prop := ∀ ⦃x y : X⦄ (p : x ⟶ y), s.Carries p

theorem compose {p : x ⟶ y} {q : y ⟶ z} (h : s.Carries p) (k : s.Carries q) :
    s.Carries (p ≫ q) := by
  intro i
  obtain ⟨j,u,hu⟩ := h i
  obtain ⟨l,v,hv⟩ := k j
  refine ⟨l,u ≫ v,?_⟩
  rw [F.map_comp,← Category.assoc,hu,Category.assoc,hv,Category.assoc]

theorem cosets (h : s.Lifts) (b : Y) (t : ∀ i, s.tip (F.obj b) i ⟶ b)
    (g : F.obj b ⟶ F.obj b) :
    ∃ j, ∃ v : b ⟶ b, g = (s.meet (F.obj b) j ≫ F.map (t j)) * (F.mapVertexGroup b) v := by
  let i := Classical.arbitrary s.I
  let a : F.obj b ⟶ F.obj b := s.meet (F.obj b) i ≫ F.map (t i)
  obtain ⟨j,u,k⟩ := h (a * g⁻¹) i
  let q := F.map (Groupoid.inv (t i) ≫ u ≫ t j)
  let b' := s.meet (F.obj b) j ≫ F.map (t j)
  have e : a * q = a * g⁻¹ * b' := by
    unfold q b'
    rw [F.map_comp,F.map_comp]
    change (s.meet _ i ≫ F.map _) ≫ _ ≫ _ ≫ _ = (a * g⁻¹) ≫ _ ≫ _
    rw [Category.assoc,← Category.assoc (F.map (t i)),← F.map_comp,Groupoid.comp_inv,F.map_id,
      Category.id_comp,← Category.assoc,k,Category.assoc]
  have l : q = g⁻¹ * b' := mul_left_cancel (e.trans (mul_assoc _ _ _))
  refine ⟨j,(Groupoid.inv (t i) ≫ u ≫ t j)⁻¹,?_⟩
  rw [map_inv]
  change g = b' * q⁻¹
  rw [l,mul_inv_rev,inv_inv,mul_inv_cancel_left]

theorem index (h : s.Lifts) (b : Y) (t : ∀ i, s.tip (F.obj b) i ⟶ b) :
    (F.mapVertexGroup b).range.FiniteIndex := by
  let H := (F.mapVertexGroup b).range
  let σ : s.I → ((F.obj b ⟶ F.obj b) ⧸ H) :=
    fun i => QuotientGroup.mk (s.meet (F.obj b) i ≫ F.map (t i))
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  refine Finite.of_surjective σ (fun x => ?_)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨i,v,e⟩ := s.cosets h b t g
  refine ⟨i,QuotientGroup.eq.mpr ⟨v,?_⟩⟩
  rw [e,inv_mul_cancel_left]

end Sheets

end LeanK6.Divisibility.FiniteDescent
end

