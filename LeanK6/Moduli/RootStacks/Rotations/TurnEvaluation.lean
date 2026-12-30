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

public import LeanK6.Moduli.RootStacks.Rotations.TurnStack
public import LeanK6.Moduli.RootStacks.Rotations.TurnPaths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 128000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

open RootComparison RootComparison.Etale.Bundled SiteCover
open scoped CategoryTheory.Prod

abbrev binary (r : ℕ) [NeZero r] :=
  (rootStack 3 r).pairMap (rootStack 3 r) (rootStack 3 r) (rule r).morphism

abbrev domain3 (r : ℕ) := domain 3 3 r

abbrev input (r : ℕ) [NeZero r] : Algebraic.Fibered.Family (Etale.base 3 r) (domain3 r) :=
  (binary r).pair (atlasFamily 3 r) (atlasFamily 3 r)

abbrev Matching {K : Type} [CommRing K] [Algebra ℂ K] (x : (domain3 r).Pt K)
    (z : (Bundle.objects 3 r).Pt K) :=
  (atlasFamily 3 r).obj z ⟶ (input r).obj x

abbrev pairCurves (r : ℕ) [NeZero r] :=
  CategoryTheory.Prod.fst _ (Section (roots 3 r) complexPoint) ⋙ evaluateCurve 3 r ⋙ functor r

def compatibleIso {A : Type 1} [Category.{1} A] {F G H : A ⥤ RootCurve 3 r}
    (t : F ≅ G) (e : ∀ x, H.obj x = G.obj x)
    (w : ∀ {x y : A} (v : x ⟶ y),
      H.map v ≫ eqToHom (e y) = eqToHom (e x) ≫ G.map v) :
    {u : F ≅ H // ∀ x (z : RootCurve 3 r) (p : z ⟶ F.obj x) (k : Index 3),
      (p ≫ u.hom.app x).scale k = p.scale k * (t.hom.app x).scale k} :=
  ⟨t ≪≫ (NatIso.ofComponents (fun x => eqToIso (e x)) w).symm,by
    intro x z p k
    change p.scale k * ((t.hom.app x).scale k * (eqToHom (e x).symm).scale k) = _
    rw [Sew.eq_scale,mul_one]⟩

def comparisonData (r : ℕ) [NeZero r] :=
  compatibleIso (H:=pairCurves r) (rule r).compare
    (fun x => object_eq (Etale.read (evaluate.obj x.1)).frame)
    (fun p => arrow_eq (frameHom _ _ (evaluate.map p.1)))

def compared (r : ℕ) [NeZero r] : (rule r).outputPoints ⋙ evaluateCurve 3 r ≅ pairCurves r :=
  (comparisonData r).val

abbrev axisPoints (x : (domain3 r).C) := pairObject (t:=3) (s:=3) x

def matchArrow {x : (domain3 r).C} {z : (Bundle.objects 3 r).C} (p : Matching x z) :
    curve ((atlasFamily 3 r).obj z) ⟶ (pairCurves r).obj (axisPoints x) :=
  (evaluateCurve 3 r).map p ≫ (compared r).hom.app (axisPoints x)

theorem match_natural {x y : (domain3 r).C} {z w : (Bundle.objects 3 r).C}
    (p : Matching x z) (q : Matching y w) (f : axisPoints x ⟶ axisPoints y)
    (g : (atlasFamily 3 r).obj z ⟶ (atlasFamily 3 r).obj w)
    (e : g ≫ q = p ≫ (rule r).outputPoints.map f) :
    (evaluateCurve 3 r).map g ≫ matchArrow q = matchArrow p ≫ (pairCurves r).map f := by
  unfold matchArrow
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,e,
    CategoryTheory.Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg ((evaluateCurve 3 r).map p ≫ ·) ((compared r).hom.naturality f)

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
