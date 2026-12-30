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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

open LeanK6.PeriodMaps.Atlas
namespace Bridge
variable (P : Bridge A M) {x y z : P.X} {a b c : A.Obj}

abbrev Fiber (a : A.Obj) := {x : P.X // P.base x = a}

def fixed (a : A.Obj) : P.Fiber a := ⟨P.left.choose a,P.left.apply a⟩

def self (x : P.X) : P.Fiber (P.base x) := ⟨x,rfl⟩

def atChart {i : A.Obj} (h : a ∈ P.left.U i) : P.Fiber a :=
  ⟨P.left.s i a,P.left.proj i a h⟩

def pivot (x : P.Fiber a) (y : P.Fiber b) (g : a ⟶ b) : M.group :=
  P.tag (eqToHom x.property ≫ g ≫ eqToHom y.property.symm)

theorem pivot_self (g : P.base x ⟶ P.base y) :
    P.pivot (P.self x) (P.self y) g = P.tag g := by
  simp only [pivot,self,eqToHom_refl,Category.id_comp,Category.comp_id]

theorem pivot_id (x : P.Fiber a) : P.pivot x x (𝟙 a) = 1 := by
  rw [pivot,Category.id_comp,eqToHom_trans,eqToHom_refl,P.tag_id]

theorem pivot_comp (x : P.Fiber a) (y : P.Fiber b) (z : P.Fiber c)
    (g : a ⟶ b) (h : b ⟶ c) :
    P.pivot x y g * P.pivot y z h = P.pivot x z (g ≫ h) := by
  simp only [pivot,← P.tag_comp,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]

theorem pivot_inv (x y : P.Fiber a) : (P.pivot x y (𝟙 a))⁻¹ = P.pivot y x (𝟙 a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [P.pivot_comp,Category.id_comp,P.pivot_id]

theorem cast_arrow {i j : A.Obj} (e : i = a) (d : j = b) (g : a ⟶ b) :
    (⟨i,j,eqToHom e ≫ g ≫ eqToHom d.symm⟩ : Orbifold.Arrow A.Obj) =
      ⟨a,b,g⟩ := by
  subst i j
  simp

theorem pivot_continuous {Y : Type} [TopologicalSpace Y] {s t : Y → A.Obj}
    (u : ∀ w, P.Fiber (s w)) (v : ∀ w, P.Fiber (t w)) (g : ∀ w, s w ⟶ t w)
    (hu : Continuous fun w => (u w).val) (hv : Continuous fun w => (v w).val)
    (hg : Continuous fun w => (⟨_,_,g w⟩ : Orbifold.Arrow A.Obj)) :
    IsLocallyConstant fun w => P.pivot (u w) (v w) (g w) := by
  apply P.continuous_code (⟨_,hu⟩) (⟨_,hv⟩)
    (fun w => eqToHom (u w).property ≫ g w ≫ eqToHom (v w).property.symm)
  exact hg.congr (fun w => (cast_arrow (u w).property (v w).property (g w)).symm)

theorem pivot_path {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {s t : Y → A.Obj} (u : ∀ w, P.Fiber (s w)) (v : ∀ w, P.Fiber (t w))
    (g : ∀ w, s w ⟶ t w)
    (hu : Continuous fun w => (u w).val) (hv : Continuous fun w => (v w).val)
    (hg : Continuous fun w => (⟨_,_,g w⟩ : Orbifold.Arrow A.Obj)) (d e : Y) :
    P.pivot (u d) (v d) (g d) = P.pivot (u e) (v e) (g e) :=
  (P.pivot_continuous u v g hu hv hg).apply_eq_of_preconnectedSpace d e

def adjust (u : P.Fiber a) := P.pivot u (P.fixed a) (𝟙 a)

def mark (g : a ⟶ b) := P.pivot (P.fixed a) (P.fixed b) g

theorem mark_id (a : A.Obj) : P.mark (𝟙 a) = 1 := P.pivot_id _

theorem mark_comp (g : a ⟶ b) (h : b ⟶ c) : P.mark (g ≫ h) = P.mark g * P.mark h :=
  (P.pivot_comp _ (P.fixed b) _ g h).symm

theorem mark_square (u : P.Fiber a) (v : P.Fiber b) (g : a ⟶ b) :
    P.adjust u * P.mark g * (P.adjust v)⁻¹ = P.pivot u v g := by
  rw [adjust,adjust,mark,P.pivot_inv,P.pivot_comp,P.pivot_comp,Category.id_comp,Category.comp_id]

theorem adjust_pair (u v : P.Fiber a) :
    P.adjust u * (P.adjust v)⁻¹ = P.pivot u v (𝟙 a) := by
  simpa only [P.mark_id,mul_one] using P.mark_square u v (𝟙 a)

end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

