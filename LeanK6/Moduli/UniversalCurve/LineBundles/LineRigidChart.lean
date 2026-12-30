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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Screens

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.ProjectiveLine.Fixing

open Universal

variable {Y Z : Site} {K : Type} [Field K] [Algebra ℂ K]

def valueAt (f : Y ⟶ spec K) (w : PLine Y.unop) : space Y ⟶ line (spec K) :=
  (ofPair f w).val

theorem injective (f : Y ⟶ spec K) : Function.Injective (valueAt f) :=
  fun _ _ e => (ofPair f).injective (Subtype.ext e)

theorem pull (f : Y ⟶ spec K) (w : PLine Y.unop) (g : Z ⟶ Y) :
    send g ≫ valueAt f w = valueAt (g ≫ f) (PLine.map g.unop.hom.toRingHom w) :=
  congrArg Subtype.val (ofPair_pull f w g)

theorem pull_affine (f : Y ⟶ spec K) (x : Y.unop) (g : Z ⟶ Y) :
    send g ≫ valueAt f (PLine.affine x) =
      valueAt (g ≫ f) (PLine.affine (g.unop.hom x)) := by
  rw [pull,PLine.map_affine]
  rfl

theorem affine_injective (f : Y ⟶ spec K) {x y : Y.unop}
    (h : valueAt f (PLine.affine x) = valueAt f (PLine.affine y)) : x = y :=
  PLine.affine_injective (injective f h)

variable (e : line (spec K) ≅ line (spec K))
variable (hb : e.hom ≫ proj (spec K) = proj (spec K))
variable (hi : Geometry.constant (PLine.infinity (R:=K)) ≫ e.hom =
  Geometry.constant (PLine.infinity (R:=K)))

include hi

theorem preserves_infinity (f : Y ⟶ spec K) :
    valueAt f PLine.infinity ≫ e.hom = valueAt f PLine.infinity := by
  have k : send f ≫ Geometry.constant (PLine.infinity (R:=K)) = valueAt f PLine.infinity := by
    rw [Geometry.send_constant,PLine.map_infinity]
    rfl
  rw [← k,Category.assoc,hi]

theorem avoids_infinity (f : Y ⟶ spec K) [Nontrivial Y.unop] (x : Y.unop) :
    valueAt f (PLine.affine x) ≫ e.hom ≠ valueAt f PLine.infinity := by
  intro k
  exact PLine.affine_ne_infty x (injective f
    ((cancel_mono e.hom).mp (k.trans (preserves_infinity e hi f).symm)))

theorem represented_finite (f : Y ⟶ spec K) (x : Y.unop) (z : PLine Y.unop)
    (h : valueAt f (PLine.affine x) ≫ e.hom = valueAt f z) :
    ∃ y : Y.unop, z = PLine.affine y := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep z
  apply (parameter_iff false q).mpr
  apply detected_unit
  intro L _ _ φ
  let g : spec L ⟶ Y := (CommAlgCat.ofHom φ).op
  change IsUnit (φ.toRingHom (side false q))
  rw [side_map,← parameter_iff]
  rcases PLine.cases (PLine.mk (q.push φ.toRingHom)) with a|a
  · exact a
  have l := congrArg (fun u : space Y ⟶ line (spec K) => send g ≫ u) h
  dsimp only at l
  rw [← Category.assoc,pull_affine,pull] at l
  change _ = valueAt (g ≫ f) (PLine.mk (q.push φ.toRingHom)) at l
  rw [a] at l
  exact (avoids_infinity e hi (g ≫ f) _ l).elim

include hb in
theorem affine_image (f : Y ⟶ spec K) (x : Y.unop) :
    ∃ y : Y.unop, valueAt f (PLine.affine x) ≫ e.hom = valueAt f (PLine.affine y) := by
  let u : Models.At (proj (spec K)) f :=
    ⟨valueAt f (PLine.affine x) ≫ e.hom,by rw [Category.assoc,hb]; exact (ofPair f _).property⟩
  obtain ⟨P,c,k⟩ := represented f u
  have a {Z : Site} (g : Z ⟶ Y) (hg : P g) :
      ∃ y : Z.unop, send g ≫ u.val = valueAt (g ≫ f) (PLine.affine y) := by
    obtain ⟨z,h⟩ := k g hg
    have l : send g ≫ u.val = valueAt (g ≫ f) z := congrArg Subtype.val h
    have r : valueAt (g ≫ f) (PLine.affine (g.unop.hom x)) ≫ e.hom =
        valueAt (g ≫ f) z := by
      rw [← pull_affine,Category.assoc]
      exact l
    obtain ⟨y,rfl⟩ := represented_finite e hi _ _ _ r
    exact ⟨y,l⟩
  let y : ∀ {Z : Site} (g : Z ⟶ Y), P g → Z.unop := fun g hg => (a g hg).choose
  have l {Z : Site} (g : Z ⟶ Y) (hg : P g) :
      send g ≫ u.val = valueAt (g ≫ f) (PLine.affine (y g hg)) := (a g hg).choose_spec
  have natural {Z W : Site} (g : Z ⟶ Y) (hg : P g) (b : W ⟶ Z) :
      b.unop.hom (y g hg) = y (b ≫ g) (P.downward_closed hg b) := by
    apply affine_injective (b ≫ g ≫ f)
    rw [← pull_affine,← l g hg,← Category.assoc,← send_comp,l _ (P.downward_closed hg b),
      Category.assoc]
  obtain ⟨v,w⟩ := Frame.Transport.glue_scalar c y natural
  refine ⟨v,?_⟩
  change u.val = _
  apply Models.separated c
  intro Z g hg
  rw [l _ hg,pull_affine,w _ hg]

end Models.ProjectiveLine.Fixing

end LeanK6.Divisibility.RootAlgebra.Ratios
end
