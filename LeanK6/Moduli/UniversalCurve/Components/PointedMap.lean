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

public import LeanK6.Moduli.UniversalCurve.Components.PointedFamily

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

def ofEq (e : X.base hm = f ≫ Y.base hm) : Map X Y f := by
  have sq : (X.p ≫ f) ≫ Y.base hm = X.total hm ≫ Models.projection hm := by
    rw [Category.assoc,← e,X.square]
  let a := (Y.cartesian hm).lift _ _ sq
  have ep : a ≫ Y.p = X.p ≫ f := (Y.cartesian hm).lift_fst _ _ _
  have eq : a ≫ Y.total hm = X.total hm := (Y.cartesian hm).lift_snd _ _ _
  refine ⟨a,ep,?_,(Contraction.System.compatible_universal X.axes Y.axes hm a).mpr eq.symm⟩
  intro i
  apply (Y.cartesian hm).hom_ext
  · rw [Category.assoc,ep,← Category.assoc,X.isSection,Category.id_comp,Category.assoc,
      Y.isSection,Category.comp_id]
  · rw [Category.assoc,eq,X.marked,Category.assoc,Y.marked,e,Category.assoc]

theorem exists_iff : Nonempty (Map X Y f) ↔ X.base hm = f ≫ Y.base hm :=
  ⟨fun ⟨u⟩ => u.base_eq hm, fun e => ⟨ofEq hm e⟩⟩

include hm in
theorem cartesian (u : Map X Y f) : IsPullback X.p u.hom f Y.p := by
  refine IsPullback.of_bot ?_ u.over.symm (Y.cartesian hm)
  rw [← u.base_eq hm, ← u.total_eq hm]
  exact X.cartesian hm

include hm in
theorem unique (u v : Map X Y f) : u = v := by
  have e := (Y.cartesian hm).hom_ext (u.over.trans v.over.symm)
    ((u.total_eq hm).symm.trans (v.total_eq hm))
  cases u
  cases v
  simp_all only

end Map
end Pointed

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
