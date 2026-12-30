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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ModelBaseChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


open CategoryTheory.Limits

namespace Models
open Universal

namespace FamilyOf

variable {S X T : Site} {m : ℕ} (hm : 2 ≤ m) (d : Data m S.unop) (v : X ⟶ S)

theorem baseChange_eq : send v ≫ base hm d = base hm (imageOf d v) :=
  (classify hm X).eq_symm_apply.mpr (along hm d v)

def baseChange : curve hm (imageOf d v) ⟶ curve hm d :=
  transfer hm _ (base hm d) (send v) (baseChange_eq hm d v)

theorem baseChange_base :
    baseChange hm d v ≫ π hm d = π hm (imageOf d v) ≫ send v :=
  transfer_base _ _ _ _ _

theorem baseChange_total :
    baseChange hm d v ≫ total hm d = total hm (imageOf d v) :=
  transfer_total _ _ _ _ _

theorem baseChange_cartesian :
    IsPullback (baseChange hm d v) (π hm (imageOf d v)) (π hm d) (send v) :=
  transfer_square _ _ _ _ _

theorem baseChange_mark (i : Option (Fin m)) :
    mark hm (imageOf d v) i ≫ baseChange hm d v = send v ≫ mark hm d i :=
  transfer_mark _ _ _ _ _ _

theorem baseChange_raw (a : T ⟶ X) (p : Data.Curve (imageOf (imageOf d v) a)) :
    raw hm (imageOf d v) a p ≫ baseChange hm d v = raw hm d (a ≫ v) p := by
  apply pullback.hom_ext
  · change _ ≫ π hm d = _ ≫ π hm d
    rw [Category.assoc,baseChange_base,← Category.assoc,raw_base,raw_base,send_comp]
  · change _ ≫ total hm d = _ ≫ total hm d
    rw [Category.assoc,baseChange_total]
    obtain ⟨u,rfl⟩ := Quotient.exists_rep p
    apply (classify (Models.next hm) T).injective
    exact (classify_raw hm (imageOf d v) a u).trans (classify_raw hm d (a ≫ v) u).symm

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
