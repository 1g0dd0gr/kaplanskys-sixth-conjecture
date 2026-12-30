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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocCoherence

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

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s n a) (A : Plan d t) (B : Plan d s)

def expand (r : ℕ) [NeZero r] : inputs d r ⟶ (roots n r).diagram :=
  Diagram.pair (A.morphism r) (B.morphism r) ≫ Clutching.algebraic J r

theorem fork_projection (X : ∀ i, On (d i) r S) (f : T ⟶ S) :
    (Plan.fork J A B).projection X f =
      (project J r T).map (A.projection X f ×ₘ B.projection X f) := rfl

theorem inv_fork_projection (X : ∀ i, On (d i) r S) (f : T ⟶ S) :
    inv ((Plan.fork J A B).projection X f) =
      (project J r T).map (inv (A.projection X f) ×ₘ inv (B.projection X f)) := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [fork_projection,← CategoryTheory.Functor.map_comp]
  refine Eq.trans ?_ ((project J r T).map_id ((A.stack X).restrict f,(B.stack X).restrict f))
  exact congrArg ((project J r T).map) (CategoryTheory.Prod.hom_ext
    (IsIso.hom_inv_id _) (IsIso.hom_inv_id _))

def expandIso (r : ℕ) [NeZero r] :
    (Plan.fork J A B).morphism r ≅ expand J A B r := by
  refine StrongTrans.isoMk (fun _ => Iso.refl _) ?_
  intro u v f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  let g := f.as.unop
  change 𝟙 _ ≫ 𝟙 _ ≫
    (project J r v.as.unop).map (inv (A.projection x g) ×ₘ inv (B.projection x g)) ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = inv ((Plan.fork J A B).projection x g) ≫
        (Section.pull (roots n r) g).map (𝟙 _)
  rw [inv_fork_projection,(Section.pull (roots n r) g).map_id]
  simp only [Category.id_comp,Category.comp_id]
  exact (Category.comp_id _).symm

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
