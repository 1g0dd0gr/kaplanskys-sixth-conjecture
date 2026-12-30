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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchContinuity
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchAlgebraic
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchPointMap
public import LeanK6.Moduli.RootStacks.Equations.SewFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

open SiteCover Bundled
open scoped CategoryTheory.Prod

abbrev pairCurves (r : ℕ) [NeZero r] :=
  ((evaluateCurve t r).prod (evaluateCurve s r)) ⋙ Sew.functor J r

theorem raw_object (u : Section (roots t r) complexPoint × Section (roots s r) complexPoint) :
    (pairCurves J r).obj u = (rule J r).complexPair.obj u :=
  Sew.object_eq J (read (evaluate.obj u.1)).frame (read (evaluate.obj u.2)).frame

omit [NeZero r] in
theorem composition_scale {x y z : Moduli.RootCurve n r}
    (u : x ⟶ y) (v : y ⟶ z) (k : Moduli.Index n) :
    (u ≫ v).scale k = u.scale k * v.scale k := rfl

def attach {C : Type*} [Category.{1} C] (A B E : C ⥤ Moduli.RootCurve n r)
    (e : ∀ u, A.obj u = B.obj u)
    (h : ∀ {x y : C} (p : x ⟶ y),
      A.map p ≫ eqToHom (e y) = eqToHom (e x) ≫ B.map p)
    (f : E ≅ B) :
    {i : E ≅ A // ∀ u (k : Moduli.Index n), (i.hom.app u).scale k = (f.hom.app u).scale k} := by
  let a : A ≅ B := NatIso.ofComponents (fun x => eqToIso (e x)) h
  refine ⟨f ≪≫ a.symm,fun u k => ?_⟩
  change (f.hom.app u ≫ a.inv.app u).scale k = _
  have g : (a.inv.app u).scale k = 1 := Sew.eq_scale (e u).symm k
  rw [composition_scale,g,mul_one]

def geometric (r : ℕ) [NeZero r] :
    {i : (rule J r).outputPoints ⋙ evaluateCurve n r ≅ pairCurves J r //
      ∀ u (k : Moduli.Index n), (i.hom.app u).scale k = ((rule J r).compare.hom.app u).scale k} :=
  attach (n:=n) (r:=r) (pairCurves J r) (rule J r).complexPair
    ((rule J r).outputPoints ⋙ evaluateCurve n r) (raw_object J)
    (fun p =>
      Sew.arrow_eq J (frameHom _ _ (evaluate.map p.1)) (frameHom _ _ (evaluate.map p.2)))
    (rule J r).compare

abbrev pairObject (x : (domain t s r).C) :=
  ((atlasFamily t r).obj (Affine.left x), (atlasFamily s r).obj (Affine.right x))

def readMatch {x : (domain t s r).C} {z : (Bundle.objects n r).C} (p : Isom J x z) :
    curve ((atlasFamily n r).obj z) ⟶ (pairCurves J r).obj (pairObject x) :=
  (evaluateCurve n r).map p ≫ (geometric J r).val.hom.app (pairObject x)

theorem comparison_scale {A B : Atlas} [A.Prestack] [B.Prestack] (F : Rule A B n r)
    (X : Section A complexPoint) (Y : Section B complexPoint) (Z : Section (roots n r) complexPoint)
    (p : Z.Hom (F.output X Y)) (k : Moduli.Index n)
    (h : Z.domain (𝟙 _)) (g : F.domain X Y (𝟙 _)) :
    ((evaluateCurve n r).map p).scale k * (F.compare.hom.app (X,Y)).scale k =
      (Framed.scale (F.frameArrow p (𝟙 _) h g) k).val := rfl

theorem readMatch_scale {x : (domain t s r).C} {z : (Bundle.objects n r).C} (p : Isom J x z)
    (k : Moduli.Index n) :
    (readMatch J p).scale k = coefficient J p k := by
  rw [readMatch,composition_scale,(geometric J r).property]
  let h := etale_le_pointTopology _ (common_cover (S:=complexPoint) J
      (x:=Affine.left x) (y:=Affine.right x) (z:=z)) (𝟙 _)
  exact comparison_scale (rule J r) (pairObject x).1 (pairObject x).2
    ((atlasFamily n r).obj z) p k h.1 h.2

theorem readMatch_natural {x x' : (domain t s r).C} {z z' : (Bundle.objects n r).C}
    (p : Isom J x z) (q : Isom J x' z') (f : pairObject x ⟶ pairObject x')
    (g : (atlasFamily n r).obj z ⟶ (atlasFamily n r).obj z')
    (e : g ≫ q = p ≫ (rule J r).outputPoints.map f) :
    (evaluateCurve n r).map g ≫ readMatch J q =
      readMatch J p ≫ (pairCurves J r).map f := by
  unfold readMatch
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,e,
    CategoryTheory.Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg ((evaluateCurve n r).map p ≫ ·) ((geometric J r).val.hom.naturality f)

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
