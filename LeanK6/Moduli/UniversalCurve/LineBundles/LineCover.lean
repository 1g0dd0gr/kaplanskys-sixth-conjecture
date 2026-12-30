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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineAtlas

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

namespace ProjectiveLine

open Data.Moving

variable {R S : Type} [CommRing R] [CommRing S]

theorem choose_side (w : Homogeneous R) (I : Ideal R) (hI : I.IsPrime) :
    ∃ i : Bool, side i w ∉ I := by
  by_cases h : w.num ∈ I
  · refine ⟨false,fun g => ?_⟩
    obtain ⟨a,b,e⟩ := w.coprime
    exact hI.ne_top ((Ideal.eq_top_iff_one _).mpr (e ▸
      I.add_mem (I.mul_mem_left a h) (I.mul_mem_left b g)))
  exact ⟨true,h⟩

theorem covers (X : Site) : (atlas X).Covers := by
  intro Y x
  let u : space Y ⟶ line X := x.down
  let f := AlongMap.target (proj X) u
  let v : Models.At (proj X) f := AlongMap.toPoint (proj X) u
  obtain ⟨D,c,e⟩ := represented f v
  apply etaleTopology.transitive c
  intro Z g hg
  obtain ⟨w,t⟩ := e g hg
  obtain ⟨p,rfl⟩ := Quotient.exists_rep w
  apply covers_etale
  intro I hI
  obtain ⟨i,k⟩ := choose_side p I hI
  obtain ⟨B,_,_,φ,hφ,et,J,hJ,l⟩ := Gather.basic_open (R:=Z.unop) _ _ hI k
  let W := spec B
  let b : W ⟶ Z := (CommAlgCat.ofHom φ).op
  have a : IsUnit (side i (p.push b.unop.hom.toRingHom)) := by rw [← side_map];exact hφ
  obtain ⟨z,hz⟩ := (parameter_iff i _).mpr a
  let r : W ⟶ affine X := (parameters X W).symm ⟨b ≫ g ≫ f,z⟩
  refine ⟨W,b,⟨i,r,ULift.ext ?_⟩,et,J,hJ,l⟩
  change send (b ≫ g) ≫ u = value i r
  rw [send_comp,Category.assoc,value]
  unfold r
  rw [Equiv.apply_symm_apply]
  have q : send g ≫ u = (ofPair (g ≫ f) (PLine.mk p)).val := congrArg Subtype.val t
  rw [q]
  have m := ofPair_pull (g ≫ f) (PLine.mk p) b
  rw [show PLine.map b.unop.hom.toRingHom (PLine.mk p) = Universal.parameter i z from hz] at m
  exact congrArg Subtype.val m

def ι (X : Site) (i : Bool) : space (affine X) ⟶ line X :=
  (atlas X).includeChart (covers X) i

instance open_ι (X : Site) (i : Bool) : IsOpenImmersion (ι X i).left :=
  (atlas X).include_open (covers X) i

theorem joint (x : (line X).left) : ∃ (i : Bool) (y : (space (affine X)).left),
    (ι X i).left y = x :=
  (atlas X).cover (covers X) x

theorem on_chart (i : Bool) (a : Y ⟶ affine X) :
    send a ≫ ι X i = value i a :=
  (atlas X).include_apply (covers X) i a

theorem over_base (X : Site) (i : Bool) : ι X i ≫ proj X = send (origin X) := by
  have h := on_chart i (𝟙 (affine X))
  rw [show send (𝟙 (affine X)) = 𝟙 _ from (algSpec (CommRingCat.of ℂ)).map_id _,
    Category.id_comp] at h
  rw [h,value,over,parameters_origin,Category.id_comp]

theorem transition (a b : Y ⟶ affine X) :
    send a ≫ ι X false = send b ≫ ι X true ↔
      a ≫ origin X = b ≫ origin X ∧ (parameters X Y a).2 * (parameters X Y b).2 = 1 := by
  rw [on_chart,on_chart,value,value,read_equal,mixed,parameters_origin,parameters_origin]

end ProjectiveLine

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
