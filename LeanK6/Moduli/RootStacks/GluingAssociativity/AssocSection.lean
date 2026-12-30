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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocReadVia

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


def localArrow (e : P.Same Q) (X : ∀ i, On (d i) r S) :
    Section.Partial (P.stack X) (Q.stack X) (meet X) where
  app f b c h := (P.reading X f h b).map (Q.reading X f h c) (e.bridge (values X f h))
  natural f b c h g := by
    rw [P.reading_change X f h g b,Q.reading_change X f h g c]
    have i := (meet X).downward_closed h g
    exact (P.reading X f h b).square (Q.reading X f h c)
      (P.reading X (g ≫ f) i ((P.stack X).domain.downward_closed b g))
      (Q.reading X (g ≫ f) i ((Q.stack X).domain.downward_closed c g))
      g (e.bridge (values X f h)) (e.bridge (values X (g ≫ f) i))
      (P.tileVia g (valuesChange X f h g)) (Q.tileVia g (valuesChange X f h g))
      (e.bridge_via g (valuesChange X f h g))

def component (e : P.Same Q) (X : ∀ i, On (d i) r S) : P.stack X ⟶ Q.stack X :=
  (e.localArrow X).global (covers X)

theorem component_app (e : P.Same Q) (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f)
    (b : (P.stack X).domain f) (c : (Q.stack X).domain f) :
    (e.component X).app f b c =
      (P.reading X f h b).map (Q.reading X f h c) (e.bridge (values X f h)) :=
  (e.localArrow X).global_app f b c (covers X) h

theorem read_component (e : P.Same Q) (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f)
    (b : (P.stack X).domain f) (c : (Q.stack X).domain f) :
    frameHom _ _ ((e.component X).app f b c) ≫ Q.interpret X f h c =
      P.interpret X f h b ≫ e.bridge (values X f h) := by
  rw [e.component_app X f h]
  exact (P.reading X f h b).map_iso (Q.reading X f h c) _

end Same

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
