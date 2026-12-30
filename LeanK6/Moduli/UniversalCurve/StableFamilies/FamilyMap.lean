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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineFamily
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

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

variable (L : Relative (S:=X) d e)

def apply (f : Y ⟶ X) (u : At (π hm d) f) : At (π hn e) f :=
  (points hn e f).symm ((L.pull f).map (points hm d f u))

theorem apply_points (f : Y ⟶ X) (u : At (π hm d) f) :
    points hn e f (apply hm hn d e L f u) = (L.pull f).map (points hm d f u) :=
  (points hn e f).apply_symm_apply _

def induced : AlongMap (π hm d) (π hn e) where
  app := apply hm hn d e L
  natural f u g := by
    apply (points hn e _).injective
    rw [apply_points,points_pull,points_pull,apply_points,Relative.map_pull]
    rfl

def morphism : curve hm d ⟶ curve hn e := (induced hm hn d e L).map

theorem over : morphism hm hn d e L ≫ π hn e = π hm d :=
  (induced hm hn d e L).over

theorem applied (f : Y ⟶ X) (u : At (π hm d) f) :
    points hn e f (u.comp (morphism hm hn d e L) (over hm hn d e L)) =
      (L.pull f).map (points hm d f u) := by
  refine Eq.trans ?_ (apply_points hm hn d e L f u)
  exact congrArg (points hn e f) (Subtype.ext ((induced hm hn d e L).map_at f u))

theorem proper_map : IsProper (morphism hm hn d e L).left := by
  let := proper hn e
  have h : (morphism hm hn d e L).left ≫ (π hn e).left = (π hm d).left :=
    congrArg (fun a : curve hm d ⟶ space X => a.left) (over hm hn d e L)
  have : IsProper ((morphism hm hn d e L).left ≫ (π hn e).left) := h.symm ▸ proper hm d
  exact IsProper.of_comp (morphism hm hn d e L).left (π hn e).left

theorem closed (h : ∀ {Y : Site} (f : Y ⟶ X), Function.Injective (L.eval f)) :
    IsClosedImmersion (morphism hm hn d e L).left := by
  refine (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨proper_map _ _ _ _ _,?_⟩
  apply (induced hm hn d e L).mono
  intro Y f a b k
  apply (points hm d f).injective
  apply (L.pull f).injective (fun g => h (g ≫ f))
  rw [← apply_points hm hn d e L,← apply_points hm hn d e L]
  exact congrArg (points hn e f) k

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
