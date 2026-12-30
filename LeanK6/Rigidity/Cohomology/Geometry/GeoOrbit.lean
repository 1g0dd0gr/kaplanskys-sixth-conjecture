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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoOrdered
public import LeanK6.Rigidity.Cohomology.Geometry.GeoCover

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Colored, ordered, and ordinary unordered configurations.
The stabilizer of every ordered configuration is trivial. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
variable {m : ℕ}

def permute (σ : Perm m) : Conf m ≃ₜ Conf m where
  toFun x := ⟨x.val ∘ σ,x.property.comp σ.injective⟩
  invFun x := ⟨x.val ∘ σ.symm,x.property.comp σ.symm.injective⟩
  left_inv _ := Subtype.ext (by ext i; simp)
  right_inv _ := Subtype.ext (by ext i; simp)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (σ i)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (σ.symm i)).comp continuous_subtype_val

@[simp] theorem permute_one (y : Conf m) : permute 1 y = y := rfl

theorem permute_mul (g h : Perm m) (y : Conf m) :
    permute (g*h) y = permute h (permute g y) := rfl

theorem permute_free (g : Perm m) (y : Conf m) (h : permute g y = y) : g = 1 := by
  apply Equiv.Perm.ext
  intro i
  exact y.property (congrFun (congrArg Subtype.val h) i)

variable (H : Subgroup (Perm m))

def confRel (H : Subgroup (Perm m)) : Setoid (Conf m) where
  r x y := ∃ σ : H, permute σ.val x = y
  iseqv := {
    refl := fun x => ⟨1,rfl⟩
    symm := by
      rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [Subgroup.coe_inv,← permute_mul,mul_inv_cancel,permute_one]⟩
    trans := by
      rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨g*h,rfl⟩ }

abbrev Space := Quotient (confRel H)

def project : Conf m → Space H := Quotient.mk _

theorem project_quot : IsQuotientMap (project H) := isQuotientMap_quotient_mk'

theorem project_eq (x y : Conf m) :
    project H x = project H y ↔ ∃ σ : H, permute σ.val x = y :=
  ⟨fun h => Quotient.exact (s:=confRel H) h,fun h => Quotient.sound (s:=confRel H) h⟩

theorem project_open : IsOpenMap (project H) := by
  intro U h
  rw [← (project_quot H).isOpen_preimage]
  have he : (project H) ⁻¹' (project H '' U) =
      ⋃ g : H, permute g.val '' U := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨g,hg⟩ := (project_eq H x y).mp hxy
      exact ⟨g,x,hx,hg⟩
    · rintro ⟨g,x,hx,hxy⟩
      exact ⟨x,hx,(project_eq H x y).mpr ⟨g,hxy⟩⟩
  rw [he]
  exact isOpen_iUnion (fun g => (permute g.val).isOpenMap U h)

def action : Deck (project H) H where
  onto := (project_quot H).surjective
  cont := (project_quot H).continuous
  op := project_open H
  move g := permute g.val
  mul _ _ _ := rfl
  one _ := rfl
  free g y h := Subtype.ext (permute_free _ y h)
  orbit := project_eq H

theorem cover : IsCoveringMap (project H) := (action H).covering

theorem connected : PathConnectedSpace (Space H) :=
  (action H).onto.pathConnectedSpace (action H).cont

def full (m : ℕ) : Deck (project (⊤ : Subgroup (Perm m))) (Perm m) where
  onto := (action ⊤).onto
  cont := (action ⊤).cont
  op := project_open _
  move := permute
  mul := permute_mul
  one := permute_one
  free := permute_free
  orbit x y := by
    rw [project_eq]
    exact ⟨fun ⟨g,e⟩ => ⟨g.val,e⟩,fun ⟨g,e⟩ => ⟨⟨g,trivial⟩,e⟩⟩

def forget : Space H → Space (⊤ : Subgroup (Perm m)) :=
  Quotient.lift (project ⊤) (by
    intro x y h
    obtain ⟨g,hg⟩ := (show ∃ g : H, permute g.val x = y from h)
    exact ((full _).orbit _ _).mpr ⟨g.val,hg⟩)

theorem forget_project (z : Conf m) : forget H (project H z) = project ⊤ z := rfl

theorem forget_cont : Continuous (forget H) :=
  (project_quot H).continuous_iff.mpr (full m).cont

end LeanK6.PeriodMaps.Sphere.Geo
