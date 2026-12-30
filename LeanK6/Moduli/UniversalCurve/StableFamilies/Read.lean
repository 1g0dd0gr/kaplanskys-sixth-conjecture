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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.SchemeCover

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

theorem same_point {a : X ⟶ P.U i} {b : X ⟶ P.U j}
    (e : send a ≫ P.into i = send b ≫ P.into j) : P.point i a = P.point j b := by
  let L := P.pullback i j
  have h : (send a).left ≫ (P.into i).left = (send b).left ≫ (P.into j).left :=
    congrArg (fun f : space X ⟶ P.scheme => f.left) e
  let w := L.lift (send a).left (send b).left h
  have p : w ≫ (send (P.left i j)).left = (send a).left := L.lift_fst _ _ _
  have q : w ≫ (send (P.right i j)).left = (send b).left := L.lift_snd _ _ _
  have g : w ≫ (space (P.V i j)).hom = (space X).hom := by
    rw [← Over.w (send (P.left i j)),← Category.assoc,p,Over.w]
  let u : space X ⟶ space (P.V i j) := Over.homMk w g
  obtain ⟨l,r⟩ := send_surjective u
  have p' : l ≫ P.left i j = a := by
    apply send_injective
    rw [send_comp,r]
    exact over_ext p
  have q' : l ≫ P.right i j = b := by
    apply send_injective
    rw [send_comp,r]
    exact over_ext q
  rw [← p',← q',P.agree_after]

theorem same_map {a : X ⟶ P.U i} {b : X ⟶ P.U j} (e : P.point i a = P.point j b) :
    send a ≫ P.into i = send b ≫ P.into j := by
  have u := congrArg (fun x => send (P.together i j a b e) ≫ x) (P.glue_condition i j)
  dsimp only at u
  rw [← Category.assoc,← Category.assoc,← send_comp,← send_comp,
    P.together_left,P.together_right] at u
  exact u

def locals (x : F.obj (op X)) : Sieve X where
  arrows := fun {Y} f => ∃ (i : P.I) (a : Y ⟶ P.U i), F.map f.op x = P.point i a
  downward_closed := by
    rintro Y Z f ⟨i,a,h⟩ g
    exact ⟨i,g ≫ a,by rw [op_comp,Functor.map_comp_apply,h,P.natural]⟩

def Covers : Prop := ∀ {X : Site} (x : F.obj (op X)), P.locals x ∈ etaleTopology X

def Reads (u : space X ⟶ P.scheme) (x : F.obj (op X)) : Prop :=
  ∀ {Y : Site} (f : Y ⟶ X) (i : P.I) (a : Y ⟶ P.U i),
    send f ≫ u = send a ≫ P.into i → F.map f.op x = P.point i a

theorem reads_natural {u : space X ⟶ P.scheme} {x : F.obj (op X)} (e : P.Reads u x)
    (g : Y ⟶ X) : P.Reads (send g ≫ u) (F.map g.op x) := by
  intro Z f i a h
  rw [← Functor.map_comp_apply,← op_comp]
  exact e _ _ _ (by rw [send_comp,Category.assoc,h])

variable {u v : space X ⟶ P.scheme} {x y : F.obj (op X)}

theorem reads_unique (c : Presieve.IsSheaf etaleTopology F)
    (e : P.Reads u x) (d : P.Reads u y) : x = y := by
  apply (c _ (P.covers u)).isSeparatedFor.ext
  rintro Y f ⟨i,a,h⟩
  exact (e f i a h).trans (d f i a h).symm

theorem writes_unique (e : P.Reads u x) (d : P.Reads v x) : u = v := by
  apply separated (etaleTopology.intersection_covering (P.covers u) (P.covers v))
  rintro Y f ⟨⟨i,a,h⟩,⟨j,b,g⟩⟩
  exact h.trans ((P.same_map i j ((e f i a h).symm.trans (d f j b g))).trans g.symm)

theorem reads_iff (e : P.Reads u x) (f : Y ⟶ X) (i : P.I) (a : Y ⟶ P.U i) :
    send f ≫ u = send a ≫ P.into i ↔ F.map f.op x = P.point i a := by
  refine ⟨e f i a,fun l => P.writes_unique (P.reads_natural e f) ?_⟩
  intro Z g j b h
  rw [l,P.natural]
  exact P.same_point _ _ (by rw [send_comp,Category.assoc,h])

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
