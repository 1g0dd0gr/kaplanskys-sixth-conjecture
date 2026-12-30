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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleGroupoid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

namespace Atlas
open Pseudofunctor
variable (A : Atlas) [A.Prestack]

def diagram : Base ⥤ᵖ Cat.{1,1} :=
  pseudofunctorOfIsLocallyDiscrete (B:=Base) (C:=Cat.{1,1})
    (fun S => Cat.of (Section A S.as.unop))
    (fun f => (Section.pull A f.as.unop).toCatHom)
    (fun _ => Iso.refl _) (fun _ _ => Iso.refl _)
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; exact (Category.id_comp _).trans (Category.id_comp _))
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; rfl)
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; rfl)

theorem groupoids : Diagram.Groupoids A.diagram := by
  apply Diagram.of_isIso
  intro S x y f
  suffices ∀ {a b : Section A S.as.unop} (g : a ⟶ b), IsIso g from this f
  intros
  infer_instance

variable {A} {ι : Type*} {X : ι → Site} {r : ∀ i, X i ⟶ S}

abbrev Descent (A : Atlas) [A.Prestack] (r : ∀ i, X i ⟶ S) := A.diagram.DescentData r

end Atlas

end LeanK6.Divisibility.RootComparison.Etale
end
