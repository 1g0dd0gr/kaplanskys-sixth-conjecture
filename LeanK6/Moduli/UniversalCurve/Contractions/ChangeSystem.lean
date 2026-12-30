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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClassicalCharts
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionCompatibility
public import LeanK6.Moduli.UniversalCurve.StableFamilies.DegreeOne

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

namespace Contraction.System

open Models Universal RootComparison.Etale AlgebraicGeometry

variable {A B A' B' : SchemeOver} {m : ℕ}
variable {p : A ⟶ B} {p' : A' ⟶ B'}
variable {s : Option (Fin m) → (B ⟶ A)} {s' : Option (Fin m) → (B' ⟶ A')}
variable (C : System p s) {a : A' ⟶ A} {b : B' ⟶ B}
variable (sq : IsPullback p' a b p) (mk : ∀ i, s' i ≫ a = b ≫ s i)

def change : System p' s' where
  allows := fun {_} u {_} x t => C.allows (u ≫ a) x t
  pull := by
    intro X Y u D x t h f
    rw [Category.assoc]
    exact C.pull h f
  mark := by
    intro X u D x t h i
    rw [Category.assoc,Category.assoc,mk,← Category.assoc p' b,sq.w,Category.assoc,
      ← Category.assoc u a]
    exact C.mark h i
  linked := by
    intro X u D E x y t w h k
    exact C.linked h k
  enough := by
    intro X u
    obtain ⟨P,h,k⟩ := C.enough (u ≫ a)
    refine ⟨P,h,?_⟩
    intro Y f hf D
    rw [Category.assoc]
    exact k f hf D

theorem change_compatible : (C.change sq mk).Compatible C a := by
  intro X u D x y t w h k
  exact C.linked h k

namespace Fiber

open Models.Change

variable {X : Site} (t : space X ⟶ B')

def iso : Models.Change.source p (t ≫ b) ≅ Models.Change.source p' t :=
  ((IsPullback.of_hasPullback p' t).paste_horiz sq.flip).isoPullback.symm

theorem base : (iso sq t).hom ≫ toBase p' t = toBase p (t ≫ b) :=
  ((IsPullback.of_hasPullback p' t).paste_horiz sq.flip).isoPullback_inv_snd

theorem original_eq : (iso sq t).hom ≫ original p' t ≫ a = original p (t ≫ b) :=
  ((IsPullback.of_hasPullback p' t).paste_horiz sq.flip).isoPullback_inv_fst

theorem onto (x : (Models.Change.source p' t).left) :
    ∃ y : (Models.Change.source p (t ≫ b)).left, (iso sq t).hom.left y = x :=
  ⟨(iso sq t).inv.left x,congrArg (fun f : Models.Change.source p' t ⟶ Models.Change.source p' t => f.left x)
    (iso sq t).inv_hom_id⟩

include sq

theorem reduced (h : AlgebraicGeometry.IsReduced (Models.Change.source p (t ≫ b)).left) :
    AlgebraicGeometry.IsReduced (Models.Change.source p' t).left := by
  have : AlgebraicGeometry.IsReduced ((Over.forget _).obj (Models.Change.source p (t ≫ b))) := h
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso (iso sq t)).inv

theorem connected (h : PreconnectedSpace (Models.Change.source p (t ≫ b)).left) :
    PreconnectedSpace (Models.Change.source p' t).left := by
  constructor
  have k : _root_.IsPreconnected (Set.univ : Set (Models.Change.source p (t ≫ b)).left) :=
    isPreconnected_univ
  have e := k.image (iso sq t).hom.left (iso sq t).hom.left.continuous.continuousOn
  rw [Set.image_univ,Set.range_eq_univ.mpr (onto sq t)] at e
  exact e

variable {K : Type} [Field K] [Algebra ℂ K]
variable {v : space (spec K) ⟶ B'} (L : TestLines p (v ≫ b) m)

def lines : TestLines p' v m where
  reduced := reduced sq v L.reduced
  connected := connected sq v L.connected
  map D := L.map D ≫ (iso sq v).hom
  base D := by rw [Category.assoc,base,L.base]
  cover x := by
    obtain ⟨y,rfl⟩ := onto sq v x
    obtain ⟨D,z,rfl⟩ := L.cover y
    exact ⟨D,z,rfl⟩

theorem point (D : Distance m) (z : PLine K) :
    (lines sq L).point D z ≫ a = L.point D z := by
  change ((Geometry.constant z ≫ L.map D ≫ (iso sq v).hom) ≫ original p' v) ≫ a =
    (Geometry.constant z ≫ L.map D) ≫ original p (v ≫ b)
  rw [Category.assoc,Category.assoc,Category.assoc,original_eq,Category.assoc]

theorem reads {E D : Distance m} {z w : PLine K} (h : L.Reads C E z D w) :
    (lines sq L).Reads (C.change sq mk) E z D w := by
  obtain ⟨x,u,h,k⟩ := h
  refine ⟨x,u,?_,k⟩
  change C.allows ((lines sq L).point E z ≫ a) x u
  rw [point]
  exact h

theorem splits (h : L.Splits C) : (lines sq L).Splits (C.change sq mk) := by
  refine ⟨fun D z => reads C sq mk L (h.1 D z),?_⟩
  intro D E ne
  have q : ¬ Set.range (L.map E).left ⊆ Set.range (L.map D).left := by
    intro sub
    apply ne
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,e⟩ := sub (show (L.map E).left x ∈ Set.range (L.map E).left from ⟨x,rfl⟩)
    exact ⟨y,congrArg (iso sq v).hom.left e⟩
  obtain ⟨w,k⟩ := h.2 D E q
  exact ⟨w,fun z => reads C sq mk L (k z)⟩

end Fiber

theorem change_degreeOne (h : Classification.DegreeOne C) :
    Classification.DegreeOne (C.change sq mk) := by
  intro K _ _ _ t
  obtain ⟨L,k⟩ := h K (t ≫ b)
  exact ⟨Fiber.lines sq L,Fiber.splits C sq mk L k⟩

end Contraction.System

end LeanK6.Divisibility.RootAlgebra.Ratios
end
