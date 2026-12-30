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

public import LeanK6.Moduli.UniversalCurve.Components.TreeGeometry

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

namespace FamilyOf

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : Data m X.unop) (e : Data n X.unop)

open Data.Moving

abbrev total := Pull.total hm (base hm d)

theorem classify_raw (f : Y ⟶ X) (p : Data.Moving (imageOf d f)) :
    classify (Models.next hm) Y (raw hm d f (Data.Moving.point p) ≫ total hm d) =
      global p.augment := by
  rw [← oneMore_sections]
  change oneMore m Y (points hm d f (realize hm d f (Data.Moving.point p))).val = _
  rw [points_realize]
  exact represent_augment (S:=Y) p

theorem recover (u : space Y ⟶ curve hm d) (f : Y ⟶ X) (e : u ≫ π hm d = send f)
    {a : Data m Y.unop} (p : Data.Moving a)
    (h : classify (Models.next hm) Y (u ≫ total hm d) = global p.augment) :
    ∃ v : Data.Moving (imageOf d f), u = raw hm d f (Data.Moving.point v) := by
  have k : a.Rel (imageOf d f) := by
    apply global_iff (S:=Y) |>.mp
    change Universal.forget (global (S:=Y) p.augment) = _
    rw [← h,← Models.forget,Category.assoc,total,← Pull.square,← Category.assoc]
    change classify hm Y ((u ≫ π hm d) ≫ base hm d) = _
    rw [e,along]
  refine ⟨p.rebase k,?_⟩
  apply pullback.hom_ext
  · exact e.trans (raw_base hm d f _).symm
  · apply (classify (Models.next hm) Y).injective
    change classify _ _ (u ≫ total hm d) = classify _ _ (_ ≫ total hm d)
    rw [h,classify_raw]
    exact global_iff.mpr (augment_iff.mpr ⟨k,(rebase_match p k).symm⟩)

theorem from_window {T : Tree m} (q : Windows.Slot T)
    (u : space Y ⟶ curve hm d) (v : Y ⟶ Window.patch hm q)
    (e : u ≫ total hm d = send v ≫ Window.onto hm q) :
    ∃ (f : Y ⟶ X) (p : Data.Moving (imageOf d f)),
      u = raw hm d f (Data.Moving.point p) ∧ IsUnit (Windows.opening hm p q) := by
  let f := AlongMap.target (π hm d) u
  have k : classify (Models.next hm) Y (u ≫ total hm d) = Window.value hm q v := by
    rw [e,Window.classify_onto]
  obtain ⟨p,t⟩ := recover hm d u f (AlongMap.toPoint _ _).property
    (Window.moving hm q (Window.values hm q Y v)) k
  exact ⟨f,p,t,(Window.image_iff hm q p).mpr ⟨v,by rw [t,classify_raw] at k;exact k⟩⟩

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
