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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocSection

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

variable [Fact (2 ≤ n)] [Finite ι] {X : ∀ i, On (d i) r S} {Y : ∀ i, On (d i) r T}
namespace Same


theorem descend_natural (e : P.Same Q) (f : T ⟶ S) (u : ∀ i, (X i).restrict f ⟶ Y i) :
    P.descend f u ≫ e.component Y = (e.component X).restrict f ≫ Q.descend f u := by
  refine Section.Hom.ext_cover (etaleTopology.intersection_covering
    (etaleTopology.intersection_covering (covers Y) ((P.stack Y).cover))
    (etaleTopology.pullback_stable f (etaleTopology.intersection_covering (covers X)
      (Q.stack X).cover))) ?_
  rintro U g b c ⟨⟨k,d⟩,h,a⟩
  rw [Section.app_comp _ _ g b d c,Section.app_comp _ _ g b a c]
  apply (frameHom _ _).injective
  apply (cancel_mono (Q.interpret Y g k c)).mp
  rw [frameHom_comp,frameHom_comp,Category.assoc,e.read_component Y g k d c,
    ← Category.assoc,P.readMap f u g h k b d,Category.assoc,e.bridge_natural,
    Category.assoc,Q.readMap f u g h k a c,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ Q.tileMap (valuesDown f u g h k))
    (e.read_component X (g ≫ f) h b a).symm

theorem component_pull (e : P.Same Q) (X : ∀ i, On (d i) r S) (f : T ⟶ S) :
    P.projection X f ≫ e.component (fun i => (X i).restrict f) =
      (e.component X).restrict f ≫ Q.projection X f :=
  e.descend_natural f (fun i => 𝟙 ((X i).restrict f))

def associator (e : P.Same Q) (r : ℕ) [NeZero r] (S : Site) :
    P.operation r S ≅ Q.operation r S :=
  NatIso.ofComponents (fun X => asIso (e.component X))
    (fun {X Y} u => e.descend_natural (X:=X) (Y:=Y) (𝟙 S) u)

end Same

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
