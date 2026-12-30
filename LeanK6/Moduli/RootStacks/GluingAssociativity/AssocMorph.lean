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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocInputs
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductUniversal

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

def morphism (P : Plan d n) (r : ℕ) [NeZero r] :
    inputs d r ⟶ (roots n r).diagram where
  app u := (P.operation r u.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (P.projectionIso r f.as.unop).symm
  naturality_naturality {u v f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,(inputs d r).map₂_id,
      (roots n r).diagram.map₂_id,id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id u := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change inv (P.projection x (𝟙 u.as.unop)) ≫ 𝟙 _ =
      (P.operation r u.as.unop).map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _
    have h : P.projection x (𝟙 u.as.unop) = 𝟙 _ := P.descend_id x
    rw [h,IsIso.inv_id,(P.operation r u.as.unop).map_id x,Category.id_comp,
      Category.id_comp]
    exact Category.id_comp (𝟙 (P.stack x))
  naturality_comp {u v w} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    let a := f.as.unop
    let b := g.as.unop
    let y := (pullEach d r a).obj x
    let z := (pullEach d r b).obj y
    let h := Section.pull (roots n r) b
    change inv (P.projection x (b ≫ a)) ≫ 𝟙 _ =
      (P.operation r w.as.unop).map (𝟙 z) ≫ 𝟙 _ ≫ inv (P.projection y b) ≫ 𝟙 _ ≫
        h.map (inv (P.projection x a)) ≫ 𝟙 _
    rw [(P.operation r w.as.unop).map_id z,Category.id_comp,Category.id_comp,Category.id_comp,Category.comp_id,
      Category.comp_id,P.projection_join,IsIso.inv_comp,h.map_inv]
    rfl

def Same.modification [Finite ι] (e : P.Same Q) (r : ℕ) [NeZero r] :
    P.morphism r ≅ Q.morphism r := by
  refine StrongTrans.isoMk (fun u => Cat.Hom.isoMk (e.associator r u.as.unop)) ?_
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  let g := f.as.unop
  change e.component (fun i => (x i).restrict g) ≫ inv (Q.projection x g) =
    inv (P.projection x g) ≫ (e.component x).restrict g
  apply (cancel_epi (P.projection x g)).mp
  rw [IsIso.hom_inv_id_assoc,← Category.assoc,e.component_pull,
    Category.assoc,IsIso.hom_inv_id,Category.comp_id]

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
