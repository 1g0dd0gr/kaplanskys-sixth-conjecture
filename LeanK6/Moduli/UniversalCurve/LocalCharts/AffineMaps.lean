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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineTests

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


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace AffineCover

variable (v : ∀ {X : Site}, (space X ⟶ A) → (space X ⟶ B))
variable (l : ∀ {X Y : Site} (u : space X ⟶ A) (f : Y ⟶ X),
  v (send f ≫ u) = send f ≫ v u)

include l in
theorem compatibility (i j : I A) :
    pullback.fst (chart A i).left (chart A j).left ≫ (v (chart A i)).left =
      pullback.snd _ _ ≫ (v (chart A j)).left := by
  apply affine_test
  intro R f
  let a := f ≫ pullback.fst (chart A i).left (chart A j).left
  let b := f ≫ pullback.snd (chart A i).left (chart A j).left
  have e : a ≫ (chart A i).left = b ≫ (chart A j).left := by
    unfold a b
    rw [Category.assoc,pullback.condition,Category.assoc]
  let T := asSite (A:=A) (a ≫ (chart A i).left)
  have g : (a ≫ (chart A i).left) ≫ A.hom = (space T).hom :=
    Over.w (overSite (A:=A) (a ≫ (chart A i).left))
  let u : space T ⟶ space (patch A i) := Over.homMk a (by
    rw [Category.assoc,Over.w] at g
    exact g)
  let w : space T ⟶ space (patch A j) := Over.homMk b (by
    rw [e,Category.assoc,Over.w] at g
    exact g)
  have r : u ≫ chart A i = w ≫ chart A j := over_ext e
  have t : u ≫ v (chart A i) = w ≫ v (chart A j) := by
    obtain ⟨m,hm⟩ := send_surjective u
    obtain ⟨n,hn⟩ := send_surjective w
    rw [← hm,← hn,← l,← l,hm,hn,r]
  rw [← Category.assoc,← Category.assoc]
  exact congrArg (fun x : space T ⟶ B => x.left) t

def assemble : A.left ⟶ B.left :=
  A.left.affineCover.glueMorphisms (fun i => (v (chart A i)).left) (compatibility v l)

theorem assemble_piece (i : I A) :
    (chart A i).left ≫ assemble v l = (v (chart A i)).left :=
  A.left.affineCover.ι_glueMorphisms _ _ i

def byAffine : A ⟶ B :=
  Over.homMk (assemble v l) (by
    apply A.left.affineCover.hom_ext
    intro i
    change (chart A i).left ≫ _ = (chart A i).left ≫ _
    rw [← Category.assoc,assemble_piece,Over.w,Over.w])

theorem on_chart (i : I A) : chart A i ≫ byAffine v l = v (chart A i) :=
  over_ext (assemble_piece v l i)

theorem byAffine_apply (u : space X ⟶ A) :
    u ≫ byAffine v l = v u := by
  apply separated (covers u)
  rintro Y f ⟨i,a,e⟩
  rw [← Category.assoc,e,Category.assoc,on_chart,← l,← e,l]

end AffineCover

theorem iso_of_affine (a : A ⟶ B)
    (h : ∀ X : Site, Function.Bijective (fun u : space X ⟶ A => u ≫ a)) : IsIso a := by
  let e (X : Site) := Equiv.ofBijective _ (h X)
  let v : ∀ {X : Site}, (space X ⟶ B) → (space X ⟶ A) := fun {X} => (e X).symm
  have r {X : Site} (u : space X ⟶ B) : v u ≫ a = u := (e X).apply_symm_apply _
  have l : ∀ {X Y : Site} (u : space X ⟶ B) (f : Y ⟶ X),
      v (send f ≫ u) = send f ≫ v u := by
    intro X Y u f
    apply (h Y).1
    dsimp only
    rw [r,Category.assoc,r]
  refine ⟨AffineCover.byAffine v l,over_test ?_,over_test ?_⟩
  · intro X u
    rw [← Category.assoc,AffineCover.byAffine_apply,Category.comp_id]
    exact (e X).symm_apply_apply _
  · intro X u
    rw [← Category.assoc,AffineCover.byAffine_apply,r,Category.comp_id]

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
