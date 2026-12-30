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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationEquality
public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalTest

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
open FamilyOf
variable {m : ℕ} {hm : 2 ≤ m} {d : Data m X.unop} {D : Distance m}
variable {F G : curve (X:=X) hm d ⟶ line S}

theorem Test.unique (k : Test hm d D F G) : F = G := by
  apply local_test
  intro T _ t
  let v := toBase (π hm d) t
  obtain ⟨w,l,_⟩ := (baseChange_cartesian hm d v).exists_lift t (𝟙 _)
    (by rw [Category.id_comp];exact (toBase_eq _ _).symm)
  rw [← l,Category.assoc,Category.assoc,(k.change v).eq_local]

end Variation

theorem projection_unique {m : ℕ} (hm : 2 ≤ m) : ProjectionUnique hm := by
  intro X d D g hg h a
  exact (Variation.Test.unique
    (hm:=hm) (d:=d) (D:=D) (F:=FamilyOf.projectTo hm d D.ne) (G:=g)
    ⟨(FamilyOf.project_base hm d D.ne).trans hg.symm,fun _ _ _ => Iff.rfl,
      fun i l => (h i l).symm, fun K _ _ _ t => (a K t).symm⟩).symm

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
