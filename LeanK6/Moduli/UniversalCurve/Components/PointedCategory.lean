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

public import LeanK6.Moduli.UniversalCurve.Components.PointedMap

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

namespace Pointed
variable {m : ℕ} {B B' B'' : SchemeOver}

variable {X : Pointed m B} {Y : Pointed m B'} {Z : Pointed m B''}
  {f : B ⟶ B'} {g : B' ⟶ B''} (hm : 2 ≤ m)

namespace Map

@[ext] theorem ext {u v : Map X Y f} (e : u.hom = v.hom) : u = v := by
  cases u
  cases v
  simp_all only

variable {U V W : Pointed m B}

def identity (U : Pointed m B) : Map U U (𝟙 B) where
  hom := 𝟙 _
  over := by simp
  marks _ := by simp
  compatible := by
    apply (Contraction.System.compatible_iff ..).mpr
    intro S t
    rw [Category.comp_id]

def trans (u : Map U V (𝟙 B)) (v : Map V W (𝟙 B)) : Map U W (𝟙 B) where
  hom := u.hom ≫ v.hom
  over := by simp only [Category.assoc,v.over,u.over,Category.comp_id]
  marks i := by rw [← Category.assoc,u.marks,Category.id_comp,v.marks]
  compatible := by
    apply (Contraction.System.compatible_iff ..).mpr
    intro S t
    rw [← Category.assoc]
    exact (Contraction.System.Compatible.moving (C:=U.axes) (C':=V.axes) u.compatible t).trans
      (Contraction.System.Compatible.moving (C:=V.axes) (C':=W.axes) v.compatible _)

end Map

instance : Category (Pointed m B) where
  Hom U V := Map U V (𝟙 B)
  id := Map.identity
  comp := Map.trans
  id_comp := by intros; apply Map.ext; exact Category.id_comp _
  comp_id := by intros; apply Map.ext; exact Category.comp_id _
  assoc := by intros; apply Map.ext; exact Category.assoc _ _ _

variable {U V W : Pointed m B}

theorem base_eq (u : U ⟶ V) : U.base hm = V.base hm := by
  simpa only [Category.id_comp] using Map.base_eq hm u

def lift (e : U.base hm = V.base hm) : U ⟶ V :=
  Map.ofEq hm (by rw [Category.id_comp]; exact e)

include hm in
theorem thin (u v : U ⟶ V) : u = v := Map.unique hm u v

def isoOfEq (e : U.base hm = V.base hm) : U ≅ V where
  hom := lift hm e
  inv := lift hm e.symm
  hom_inv_id := thin hm _ _
  inv_hom_id := thin hm _ _

theorem iso_iff : Nonempty (U ≅ V) ↔ U.base hm = V.base hm :=
  ⟨fun ⟨u⟩ => base_eq hm u.hom, fun e => ⟨isoOfEq hm e⟩⟩

end Pointed

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
