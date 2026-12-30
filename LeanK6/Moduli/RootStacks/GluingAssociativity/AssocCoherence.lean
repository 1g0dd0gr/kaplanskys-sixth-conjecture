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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocMorph

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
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
open scoped Pseudofunctor.StrongTrans
variable [Fact (2 ≤ n)]

variable [Finite ι] {L : Plan d n}

namespace Same

theorem component_refl (P : Plan d n) (X : ∀ i, On (d i) r S) :
    (Same.refl P).component X = 𝟙 (P.stack X) := by
  refine Section.Hom.ext_cover (covers X) fun f b _ h => ?_
  rw [component_app _ _ _ h]
  have w : (Same.refl P).bridge (values X f h) = 𝟙 _ :=
    Same.iso_refl P (fun i => (values X f h i).value)
  rw [w,Clutching.Normal.map_id]
  rfl

theorem component_trans (e : P.Same Q) (u : Q.Same L) (X : ∀ i, On (d i) r S) :
    e.component X ≫ u.component X = (e.trans u).component X := by
  refine Section.Hom.ext_cover (etaleTopology.intersection_covering
    (covers X) (Q.stack X).cover) ?_
  rintro T f b c ⟨h,a⟩
  rw [Section.app_comp _ _ f b a c,e.component_app X f h b a,
    u.component_app X f h a c,(e.trans u).component_app X f h b c]
  refine (Clutching.Normal.map_comp (P.reading X f h b) (Q.reading X f h a)
    (L.reading X f h c) _ _).trans ?_
  exact congrArg ((P.reading X f h b).map (L.reading X f h c))
    (e.iso_trans u (fun i => (values X f h i).value))

theorem coherent (e : P.Same Q) (u : Q.Same L) (r : ℕ) [NeZero r] :
    e.modification r ≪≫ u.modification r = (e.trans u).modification r := by
  apply Iso.ext
  apply StrongTrans.homCategory.ext
  intro a
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact e.component_trans u x

end Same

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
