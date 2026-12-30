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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ComparisonIso
public import LeanK6.Moduli.UniversalCurve.Fibers.FiberConnected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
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

namespace PresentedFiber

open Components Change

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable {p : A ⟶ B} {t : space (spec K) ⟶ B} {d : Data m K}
variable (hm : 2 ≤ m) (j : Geometry.curve hm d ⟶ A)
variable (e : IsPullback j (Geometry.π hm d) p t)

omit [IsAlgClosed K] in
theorem onto (x : (Change.source p t).left) :
    ∃ y : (Geometry.curve hm d).left, e.isoPullback.hom.left y = x :=
  ⟨e.isoPullback.inv.left x,congrArg
    (fun a : Change.source p t ⟶ Change.source p t => a.left x) e.isoPullback.inv_hom_id⟩

include e

theorem connected_of_model : PreconnectedSpace (Change.source p t).left := by
  have := Geometry.connected hm d
  constructor
  have h : _root_.IsPreconnected (Set.univ : Set (Geometry.curve hm d).left) := isPreconnected_univ
  have k := h.image e.isoPullback.hom.left e.isoPullback.hom.left.continuous.continuousOn
  rw [Set.image_univ,Set.range_eq_univ.mpr (onto hm j e)] at k
  exact k

theorem reduced_of_model : AlgebraicGeometry.IsReduced (Change.source p t).left := by
  have : AlgebraicGeometry.IsReduced ((Over.forget _).obj (Geometry.curve hm d)) :=
    Geometry.reduced hm d
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso e.isoPullback).inv

def of_model : PresentedFiber p t d where
  reduced := reduced_of_model hm j e
  connected := connected_of_model hm j e
  lines := {
    map V := (Geometry.branch hm d V ≫ e.isoPullback.hom).left
    base V := by
      have k : (Geometry.branch hm d V ≫ e.isoPullback.hom) ≫ toBase p t =
          ProjectiveLine.proj (spec K) := by
        rw [Category.assoc,show e.isoPullback.hom ≫ toBase p t = Geometry.π hm d
          from e.isoPullback_hom_snd,Geometry.branch_base]
      exact congrArg (fun a : ProjectiveLine.line (spec K) ⟶ space (spec K) => a.left) k
    cover x := by
      obtain ⟨y,rfl⟩ := onto hm j e x
      obtain ⟨V,z,rfl⟩ := Geometry.joint hm d y
      exact ⟨V,z,rfl⟩ }

theorem point_of_model (V : Vtx d) (z : PLine K) :
    (of_model hm j e).point V z =
      FamilyOf.raw (X:=spec K) hm d (𝟙 (spec K)) (component d (RingHom.id K) V z) ≫ j := by
  have k : (of_model hm j e).point V z =
      Geometry.constant z ≫ (Geometry.branch hm d V ≫ e.isoPullback.hom) ≫ original p t :=
    over_ext (Category.assoc _ _ _)
  rw [k,Category.assoc (Geometry.branch _ _ _),
    show e.isoPullback.hom ≫ original p t = j from e.isoPullback_hom_fst,
    ← Category.assoc,← Geometry.indexed_component,Geometry.indexed_apply]

end PresentedFiber

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
