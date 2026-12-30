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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.WindowScheme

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


open Universal Windows Data.Moving

namespace Window

variable {m : ℕ} {T U : Tree m} (hm : 2 ≤ m) (q : Slot T) (r : Slot U)

theorem allowed (x : Pair hm q X) :
    IsUnit (opening hm (moving hm q x) q) :=
  (opening_iff hm _ _).mpr ⟨(fits T).push _,
    (test_iff hm _ q _).mpr ⟨x.2,accepts _ _ _ _⟩⟩

theorem image_iff {d : Data m X.unop} (p : Data.Moving d) :
    IsUnit (opening hm p q) ↔
      ∃ f : X ⟶ patch hm q, global (S:=X) p.augment = value hm q f := by
  constructor
  · intro h
    have k := ((opening_iff hm _ _).mp h).1
    let f := parameter (X:=X) T d k
    have e : d.Rel ((raw T).push f.unop.hom.toRingHom) :=
      global_iff.mp (realizes T d k).symm
    have t := (opening_transfer hm e (rebase_match p e).symm q).mp h
    obtain ⟨z,l⟩ := (test_iff hm ((fits T).push f.unop.hom.toRingHom) q (p.rebase e)).mp
      ((opening_iff hm _ _).mp t).2
    refine ⟨(values hm q X).symm ⟨f,z⟩,?_⟩
    rw [value,Equiv.apply_symm_apply,encode,global_iff,augment_iff]
    exact ⟨e,(rebase_match p e).symm.trans (determines _ _ _ _ _ l)⟩
  · rintro ⟨f,h⟩
    rw [value,encode,global_iff,augment_iff] at h
    exact (opening_transfer hm h.1 h.2 q).mpr (allowed hm q _)

def asRing (f : X ⟶ Y) : Y.unop →+* X.unop := f.unop.hom.toRingHom

def sample := moving hm q (values hm q (patch hm q) (𝟙 _))

theorem sample_value (f : X ⟶ patch hm q) :
    global (S:=X) ((sample hm q).push (asRing f)).augment = value hm q f := by
  have e : pull f (value hm q (𝟙 _)) = value hm q f := by
    rw [value_pull,Category.comp_id]
  rw [value,encode,pull_global] at e
  exact (global_iff.mpr ((sample hm q).augment_push (asRing f))).symm.trans e

theorem overlap (f : X ⟶ patch hm q) :
    IsUnit (f.unop.hom (opening hm (sample hm q) r)) ↔
      ∃ g : X ⟶ patch hm r, value hm q f = value hm r g := by
  change IsUnit ((asRing f) (opening hm (sample hm q) r)) ↔ _
  rw [← opening_push,← sample_value hm q f]
  exact image_iff hm r _

abbrev Index (m : ℕ) := Σ T : Tree m, Slot T

def atlas : Atlas (presheaf (m+1)) where
  I := Index m
  U i := patch hm i.2
  point i := value hm i.2
  natural i := value_pull hm i.2
  injective i := value_injective hm i.2
  key i j := opening hm (sample hm i.2) j.2
  overlap i j := overlap hm i.2 j.2

theorem covers : (atlas hm).Covers := by
  intro X x
  obtain ⟨P,c,l⟩ := forgetting_chart hm (show CrossRatios (m+1) X from x)
  refine etaleTopology.superset_covering ?_ c
  intro Y f hf
  obtain ⟨d,T,k,q,z,_,a⟩ := l f hf
  have h : IsUnit (opening hm (ofPlane hm k q z) q) :=
    (opening_iff hm _ _).mpr ⟨k,(test_iff hm k q _).mpr ⟨z,accepts _ _ _ _⟩⟩
  obtain ⟨g,e⟩ := (image_iff hm q _).mp h
  exact ⟨⟨T,q⟩,g,a.trans e⟩

end Window

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
