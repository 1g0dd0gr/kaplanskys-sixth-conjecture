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

public import LeanK6.Moduli.UniversalCurve.Representability.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

theorem restrict_id (x : Sections m S) : restrict (𝟙 S) x = x :=
  Quotient.inductionOn x fun _ => rfl

theorem restrict_comp (f : T ⟶ S) (g : U ⟶ T) (x : Sections m S) :
    restrict g (restrict f x) = restrict (g ≫ f) x :=
  Quotient.inductionOn x fun _ => rfl

def motions (m : ℕ) : Siteᵒᵖ ⥤ Type 1 where
  obj S := Sections m S.unop
  map f := ↾(restrict f.unop)
  map_id _ := by ext x; exact restrict_id x
  map_comp _ _ := by ext x; exact (restrict_comp _ _ x).symm

def identify (m : ℕ) : motions m ≅ presheaf (m+1) :=
  NatIso.ofComponents (fun S => {
    hom := ↾(oneMore m S.unop)
    inv := ↾(oneMore m S.unop).symm
    hom_inv_id := by ext x; exact (oneMore m S.unop).symm_apply_apply x
    inv_hom_id := by ext x; exact (oneMore m S.unop).apply_symm_apply x })
    (by intro S T f; ext x; exact oneMore_restrict f.unop x)

theorem descent (m : ℕ) : Presheaf.IsSheaf etaleTopology (motions m) :=
  (Presheaf.isSheaf_of_iso_iff (identify m)).mpr (sheaf _)

def curve (m : ℕ) : Sheaf etaleTopology (Type 1) := ⟨motions m,descent m⟩

def universalCurve (m : ℕ) : curve m ≅ moduli (m+1) :=
  ObjectProperty.isoMk _ (identify m)

def forgetMark (m : ℕ) : moduli (m+1) ⟶ moduli m := ObjectProperty.homMk {
  app _ := ↾forget
  naturality := by intro S T f; ext x; exact forget_pull x f.unop }

def structureMap (m : ℕ) : curve m ⟶ moduli m := ObjectProperty.homMk {
  app _ := ↾projection
  naturality := by intro S T f; ext x; exact projection_restrict f.unop x }

theorem commutes (m : ℕ) : (universalCurve m).hom ≫ forgetMark m = structureMap m := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext S
  ext x
  exact projection_eq x

def mark (l : Option (Fin m)) : CrossRatios m S → Sections m S :=
  Quotient.map (fun X => Motion.marked X l) (fun _ _ h =>
    (Motion.rel_iff _ _).mpr ⟨h,fun f hx hy => Data.Moving.Match.mark (h f hx hy) l⟩)

theorem mark_restrict (l : Option (Fin m)) (f : T ⟶ S) (x : CrossRatios m S) :
    mark l (pull f x) = restrict f (mark l x) :=
  Quotient.inductionOn x fun _ => rfl

theorem mark_projects (l : Option (Fin m)) (x : CrossRatios m S) :
    projection (mark l x) = x :=
  Quotient.inductionOn x fun _ => rfl

def marking (l : Option (Fin m)) : moduli m ⟶ curve m := ObjectProperty.homMk {
  app _ := ↾(mark l)
  naturality := by intro S T f; ext x; exact mark_restrict l f.unop x }

theorem marked_section (l : Option (Fin m)) : marking l ≫ structureMap m = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext S
  ext x
  exact mark_projects l x

theorem insert_forget (l : Option (Fin m)) :
    marking l ≫ (universalCurve m).hom ≫ forgetMark m = 𝟙 _ := by
  rw [commutes,marked_section]

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
