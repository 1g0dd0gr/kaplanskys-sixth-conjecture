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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCMeridians
public import Mathlib.Topology.Homotopy.Product

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A homotopy with moving basepoint conjugates the two based
monodromies along the tracked basepoint. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open scoped unitInterval
set_option maxHeartbeats 1000000
set_option maxRecDepth 4650
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g)

def movingStem (x : X) : Path (f x) (g x) where
  toFun t := H (t,x)
  continuous_toFun := H.toContinuousMap.continuous.comp (continuous_id.prodMk continuous_const)
  source' := H.apply_zero x
  target' := H.apply_one x

private def unitLine : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

private def recast {x y x' y' : Y} {a b : Path x y} (h : a.Homotopy b)
    (e : x' = x) (f : y' = y) : (a.cast e f).Homotopy (b.cast e f) := by
  subst x'
  subst y'
  exact h

theorem moving_square {x : X} (p : Path x x) :
    Path.Homotopic ((p.map f.continuous).trans (movingStem H x))
      ((movingStem H x).trans (p.map g.continuous)) := by
  let a : Path ((0:I),x) (0,x) := (Path.refl 0).prod p
  let b : Path ((0:I),x) (1,x) := unitLine.prod (Path.refl x)
  let c : Path ((1:I),x) (1,x) := (Path.refl 1).prod p
  have hom₀ := (Path.Homotopy.reflTrans unitLine).trans (Path.Homotopy.transRefl unitLine).symm
  have hom₁ := (Path.Homotopy.transRefl p).trans (Path.Homotopy.reflTrans p).symm
  have hom : (a.trans b).Homotopy (b.trans c) :=
    (Path.Homotopic.prodHomotopy hom₀ hom₁).cast
      (Path.trans_prod_eq_prod_trans _ _ _ _).symm
      (Path.trans_prod_eq_prod_trans _ _ _ _).symm
  let F := H.toContinuousMap
  let e0 := (H.apply_zero x).symm
  let e1 := (H.apply_one x).symm
  have hl : (((a.trans b).map F.continuous).cast e0 e1) =
      (p.map f.continuous).trans (movingStem H x) := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
    split_ifs
    · exact H.apply_zero _
    · rfl
  have hr : (((b.trans c).map F.continuous).cast e0 e1) =
      (movingStem H x).trans (p.map g.continuous) := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
    split_ifs
    · rfl
    · exact H.apply_one _
  exact ⟨(recast (hom.map F) e0 e1).cast hl hr⟩

theorem moving_conjugate {x : X} (p : Path x x) :
    Path.Homotopic (((movingStem H x).trans (p.map g.continuous)).trans (movingStem H x).symm)
      (p.map f.continuous) := by
  obtain ⟨h⟩ := moving_square H p
  let s := movingStem H x
  let q := p.map f.continuous
  exact ⟨(h.symm.hcomp (Path.Homotopy.refl s.symm)).trans
    ((Path.Homotopy.transAssoc q s s.symm).trans
      (((Path.Homotopy.refl q).hcomp (Path.Homotopy.reflTransSymm s).symm).trans
        (Path.Homotopy.transRefl q)))⟩

theorem moving_holonomy {G ι : Type*} [Group G] (D : Atlas.Charts Y G ι)
    (x : X) (γ : FundamentalGroup X x) :
    D.holonomy (f x) (push f.continuous x γ) =
      D.T (movingStem H x) * D.holonomy (g x) (push g.continuous x γ) *
        (D.T (movingStem H x))⁻¹ := by
  obtain ⟨p,rfl⟩ := PathClasses.onto γ
  change D.holonomy (f x) (loop (p.map f.continuous)) =
    D.T (movingStem H x) * D.holonomy (g x) (loop (p.map g.continuous)) *
      (D.T (movingStem H x))⁻¹
  rw [←D.stem_holonomy]
  obtain ⟨h⟩ := moving_conjugate H p
  exact congrArg (D.holonomy (f x)) (PathClasses.hom h).symm

end LeanK6.PeriodMaps.Sphere.Geo
end
