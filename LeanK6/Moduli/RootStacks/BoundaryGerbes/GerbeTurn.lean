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

public import LeanK6.Moduli.RootStacks.Ratios.Inertia
public import LeanK6.Moduli.RootStacks.Equations.SewGerbe
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchAlgebraic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed
abbrev On (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) := Section (roots m r) S

def spin (i : Option (Fin m)) (z : rootsOfUnity r S.unop) (x : Framed m r S) : x ⟶ x where
  base := .refl _
  scale k := if k = .inl i then z.val else 1
  linear k := by
    rw [Coarse.Common.weight_refl,one_mul]
    split <;> simp only [(mem_rootsOfUnity _ _).mp z.property,one_pow,mul_one]
  sections k := by
    split
    · subst k
      rw [x.value.mark,mul_zero]
    · exact one_mul _

def turn (i : Option (Fin m)) (z : rootsOfUnity r S.unop) (x : Local m r S) : x ⟶ x :=
  (frameHom _ _).symm (spin i z (frame x))

theorem turn_scale (i : Option (Fin m)) (z : rootsOfUnity r S.unop)
    (x : Local m r S) (k : Moduli.Index m) :
    scale (frameHom x x (turn i z x)) k = if k = .inl i then z.val else 1 := by
  rw [turn,Equiv.apply_symm_apply]; rfl

theorem turn_nat (i : Option (Fin m)) (z : rootsOfUnity r S.unop)
    {x y : Local m r S} (p : x ⟶ y) :
    turn i z x ≫ p = p ≫ turn i z y := by
  apply (frameHom _ _).injective
  rw [frameHom_comp,frameHom_comp]
  apply hom_ext
  intro k
  rw [scale_comp,scale_comp,turn_scale,turn_scale,mul_comm]

theorem scale_res {x y : Local m r S} (f : T ⟶ S) (p : x ⟶ y) (k : Moduli.Index m) :
    scale (frameHom _ _ ((roots m r).map f p)) k =
      Units.map f.unop.hom.toMonoidHom (scale (frameHom x y p) k) := by
  rw [Normal.frame_res]
  simp only [reset,inv_eqToHom,scale_comp,scale_eqToHom,scale_push,mul_one,one_mul]

abbrev rootMap (f : T ⟶ S) (z : rootsOfUnity r S.unop) :=
  Sew.Band.changeRoot f.unop.hom z

theorem turn_res (i : Option (Fin m)) (z : rootsOfUnity r S.unop)
    (x : Local m r S) (f : T ⟶ S) :
    (roots m r).map f (turn i z x) = turn i (rootMap f z) (x.pull f) := by
  apply (frameHom _ _).injective
  apply hom_ext
  intro k
  rw [scale_res,turn_scale,turn_scale]
  split <;> first | rfl | exact map_one _

def rotation (i : Option (Fin m)) (z : rootsOfUnity r S.unop) (X : On m r S) : X ⟶ X where
  app f h _ := turn i (rootMap f z) (X.obj f h)
  natural f _ _ g := by rw [turn_res,turn_nat]; rfl


theorem rotation_scale (i : Option (Fin m)) (z : rootsOfUnity r S.unop) (X : On m r S)
    (f : T ⟶ S) (h : X.domain f) (k : Moduli.Index m) :
    scale (frameHom _ _ ((rotation i z X).app f h h)) k =
      if k = .inl i then (rootMap f z).val else 1 :=
  turn_scale _ _ _ _

theorem rotation_nat (i : Option (Fin m)) (z : rootsOfUnity r S.unop)
    {X Y : On m r S} (p : X ⟶ Y) :
    rotation i z X ≫ p = p ≫ rotation i z Y := by
  refine Section.Hom.ext (fun f h h' => ?_)
  rw [Section.app_comp _ _ f h h h',Section.app_comp _ _ f h h' h']
  exact turn_nat _ _ _

theorem rotation_mul (i : Option (Fin m)) (z w : rootsOfUnity r S.unop) (X : On m r S) :
    rotation i (z * w) X = rotation i z X ≫ rotation i w X := by
  refine Section.Hom.ext (fun f h _ => ?_)
  rw [Section.app_comp _ _ f h h h]
  apply (frameHom _ _).injective
  rw [frameHom_comp]
  apply hom_ext
  intro k
  rw [scale_comp,rotation_scale,rotation_scale,rotation_scale]
  split
  · exact map_mul _ _ _
  · exact (one_mul _).symm

theorem rotation_res (i : Option (Fin m)) (z : rootsOfUnity r S.unop) (X : On m r S)
    (f : T ⟶ S) :
    (rotation i z X).restrict f = rotation i (rootMap f z) (X.restrict f) := rfl


theorem inertia_rotation (i : Option (Fin m)) (z : rootsOfUnity r S.unop) (X : On m r S)
    (k : Moduli.Index m) :
    Ratios.Line.inertia (rotation i z X) k = if k = .inl i then z else 1 := by
  apply Subtype.ext
  apply Ratios.Line.inertia_eq X.cover
  intro T f h
  rw [Ratios.Line.inertia_res _ _ _ h]
  refine (rotation_scale i z X f h k).trans ?_
  split
  · rfl
  · exact (map_one _).symm

theorem value_rotation (i : Option (Fin m)) (z : rootsOfUnity r S.unop) (X : On m r S) :
    Ratios.Line.inertia (rotation i z X) (.inl i) = z :=
  (inertia_rotation i z X _).trans (ite_eq_left rfl)

theorem faithful (i : Option (Fin m)) (X : On m r S) :
    Function.Injective (fun z : rootsOfUnity r S.unop => rotation i z X) := by
  intro z w e
  exact (value_rotation i z X).symm.trans ((congrArg (Ratios.Line.inertia · (.inl i)) e).trans
    (value_rotation i w X))

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
