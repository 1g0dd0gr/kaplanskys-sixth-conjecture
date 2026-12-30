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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace FamilyOf

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : Data m X.unop) (e : Data n X.unop)

variable (x : B ⟶ M m) (t : space X ⟶ B) (e : t ≫ x = base hm d)

def transfer : curve hm d ⟶ Pull.curve hm x :=
  pullback.lift (π hm d ≫ t) (total hm d) (by
    rw [Category.assoc,e]
    exact Pull.square hm (base hm d))

theorem transfer_base : transfer hm d x t e ≫ Pull.π hm x = π hm d ≫ t :=
  pullback.lift_fst _ _ _

theorem transfer_total : transfer hm d x t e ≫ Pull.total hm x = total hm d :=
  pullback.lift_snd _ _ _

theorem transfer_square :
    IsPullback (transfer hm d x t e) (π hm d) (Pull.π hm x) t := by
  apply IsPullback.flip
  refine IsPullback.of_bot ?_ (transfer_base hm d x t e).symm
    (IsPullback.of_hasPullback x (Models.projection hm))
  rw [transfer_total,e]
  exact IsPullback.of_hasPullback _ _

theorem transfer_cartesian :
    IsPullback (transfer hm d x t e).left (π hm d).left (Pull.π hm x).left t.left :=
  (transfer_square hm d x t e).map (Over.forget _)

theorem transfer_mark (i : Option (Fin m)) :
    mark hm d i ≫ transfer hm d x t e = t ≫ Pull.mark hm x i := by
  apply pullback.hom_ext
  · change _ ≫ Pull.π hm x = _ ≫ Pull.π hm x
    rw [Category.assoc,transfer_base,← Category.assoc]
    rw [show mark hm d i ≫ π hm d = 𝟙 _ from Pull.mark_base _ _ _,Category.id_comp,
      Category.assoc,Pull.mark_base,Category.comp_id]
  · change _ ≫ Pull.total hm x = _ ≫ Pull.total hm x
    rw [Category.assoc,transfer_total,Category.assoc t,Pull.mark_total hm x i,
      ← Category.assoc t,e]
    exact Pull.mark_total _ _ _

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
