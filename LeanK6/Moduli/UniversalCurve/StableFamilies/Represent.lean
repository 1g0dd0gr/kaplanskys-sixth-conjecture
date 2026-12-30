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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Read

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


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


namespace Atlas
variable (P : Atlas F) (i j k : P.I)

theorem exists_read (c : Presieve.IsSheaf etaleTopology F) (u : space X ⟶ P.scheme) :
    ∃ x : F.obj (op X), P.Reads u x := by
  let D := P.charts u
  let k : Presieve.FamilyOfElements F D.arrows :=
    fun _ _ h => P.point h.choose h.choose_spec.choose
  have l : k.Compatible := by
    intro Y Z W f g a b ha hb h
    change F.map f.op (P.point ha.choose ha.choose_spec.choose) =
      F.map g.op (P.point hb.choose hb.choose_spec.choose)
    rw [P.natural,P.natural]
    apply P.same_point
    rw [send_comp,send_comp,Category.assoc,Category.assoc,← ha.choose_spec.choose_spec,
      ← hb.choose_spec.choose_spec,← Category.assoc,← Category.assoc,← send_comp,← send_comp,h]
  have t := c _ (P.covers u)
  refine ⟨t.amalgamate k l,?_⟩
  intro Y f i a h
  have m : D f := ⟨i,a,h⟩
  rw [t.valid_glue l f m]
  exact P.same_point m.choose i (m.choose_spec.choose_spec.symm.trans h)

theorem exists_write (c : Presieve.IsSheaf etaleTopology F) (q : P.Covers)
    (x : F.obj (op X)) : ∃ u : space X ⟶ P.scheme, P.Reads u x := by
  let D := P.locals x
  let k : ∀ {Y : Site} (f : Y ⟶ X), D f → (space Y ⟶ P.scheme) :=
    fun _ h => send h.choose_spec.choose ≫ P.into h.choose
  have l : ∀ {Y Z : Site} (f : Y ⟶ X) (hf : D f) (g : Z ⟶ Y),
      send g ≫ k f hf = k (g ≫ f) (D.downward_closed hf g) := by
    intro Y Z f hf g
    dsimp only [k]
    rw [← Category.assoc,← send_comp]
    apply P.same_map
    rw [← P.natural,← hf.choose_spec.choose_spec,← Functor.map_comp_apply,← op_comp]
    exact (D.downward_closed hf g).choose_spec.choose_spec
  obtain ⟨u,e⟩ := descend (q x) k l
  refine ⟨u,?_⟩
  intro Y f i a h
  apply (c _ (etaleTopology.pullback_stable f (q x))).isSeparatedFor.ext
  intro Z g hg
  have hg' : D (g ≫ f) := hg
  rw [← Functor.map_comp_apply,← op_comp,hg'.choose_spec.choose_spec,P.natural]
  apply P.same_point
  change k (g ≫ f) hg' = _
  rw [← e,send_comp,send_comp,Category.assoc,Category.assoc,h]

def represent (c : Presieve.IsSheaf etaleTopology F) (q : P.Covers) (X : Site) :
    (space X ⟶ P.scheme) ≃ F.obj (op X) where
  toFun u := (P.exists_read c u).choose
  invFun x := (P.exists_write c q x).choose
  left_inv u := P.writes_unique (P.exists_write c q _).choose_spec (P.exists_read c u).choose_spec
  right_inv x := P.reads_unique c (P.exists_read c _).choose_spec (P.exists_write c q x).choose_spec

theorem represent_natural (c : Presieve.IsSheaf etaleTopology F) (q : P.Covers)
    (u : space X ⟶ P.scheme) (f : Y ⟶ X) :
    P.represent c q Y (send f ≫ u) = F.map f.op (P.represent c q X u) :=
  P.reads_unique c (P.exists_read c _).choose_spec (P.reads_natural (P.exists_read c u).choose_spec f)

theorem represent_chart (c : Presieve.IsSheaf etaleTopology F) (q : P.Covers)
    (a : X ⟶ P.U i) :
    P.represent c q X (send a ≫ P.into i) = P.point i a := by
  refine P.reads_unique c (P.exists_read c _).choose_spec ?_
  intro Y f j b h
  rw [P.natural]
  exact P.same_point i j (by rw [send_comp,Category.assoc,h])

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
