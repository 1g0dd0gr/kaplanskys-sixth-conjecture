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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocPull

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 134000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

open Pseudofunctor

def inputs (d : ι → ℕ) [∀ i, Fact (2 ≤ d i)] (r : ℕ) [NeZero r] : Base ⥤ᵖ Cat.{1,1} :=
  pseudofunctorOfIsLocallyDiscrete (B:=Base) (C:=Cat.{1,1})
    (fun S => Cat.of (∀ i, On (d i) r S.as.unop))
    (fun f => (pullEach d r f.as.unop).toCatHom)
    (fun _ => Iso.refl _) (fun _ _ => Iso.refl _)
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; exact (Category.id_comp _).trans (Category.id_comp _))
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; rfl)
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; rfl)

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
