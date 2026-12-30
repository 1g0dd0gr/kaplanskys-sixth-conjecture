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

public import LeanK6.Moduli.NormalizedBoundary.Equations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 48000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)]
variable {S T U V : Site}

open Slice.Lifts

def transitionArrow (W : Ambient m r S) (f : T ⟶ S) (h : W.domain f) (g : U ⟶ T) :
    Slice.Arrow ((read (W.obj f h)).push g.unop.hom.toRingHom)
      (read (W.obj (g ≫ f) (W.domain.downward_closed h g))) :=
  W.change f h g

structure ChartFamily (W : Ambient m r S) where
  point : ∀ {T : Site} (f : T ⟶ S) (h : W.domain f),
    Slice.Lifts (read (W.obj f h))
  agreement : ∀ {T U : Site} (f : T ⟶ S) (h : W.domain f) (g : U ⟶ T),
    Slice.Lifts.change (transitionArrow W f h g) (push g.unop.hom (point f h)) =
      point (g ≫ f) (W.domain.downward_closed h g)

variable {W W' : Ambient m r S}

namespace Fiber

def chart (p : Fiber W) (f : T ⟶ S) (h : W.domain f) : Slice.Lifts (read (W.obj f h)) :=
  (Slice.normalizedPoints _).symm ⟨p.val.pull f,p.property f h⟩

theorem chart_components (p : Fiber W) (f : T ⟶ S) (h : W.domain f) :
    (p.chart f h).components = p.val.pull f :=
  components_inverse _

theorem chart_agreement (p : Fiber W) (f : T ⟶ S) (h : W.domain f) (g : U ⟶ T) :
    Slice.Lifts.change (transitionArrow W f h g) (push g.unop.hom (p.chart f h)) =
      p.chart (g ≫ f) (W.domain.downward_closed h g) := by
  apply Slice.Lifts.ext
  rw [change_components,push_components,chart_components,chart_components]
  rfl

theorem chart_pull (p : Fiber W) (f : T ⟶ S) (g : U ⟶ T)
    (h : (W.restrict f).domain g) :
    (p.pull f).chart g h = p.chart (g ≫ f) h := rfl

theorem chart_change [NeZero r] (u : W ⟶ W') (p : Fiber W) (f : T ⟶ S)
    (h : W.domain f) (h' : W'.domain f) :
    Slice.Lifts.change (u.app f h h') (p.chart f h) = (change u p).chart f h' := by
  apply Slice.Lifts.ext
  rw [change_components,chart_components,chart_components]
  rfl

def family (p : Fiber W) : ChartFamily W where
  point := p.chart
  agreement := p.chart_agreement

end Fiber

namespace ChartFamily

@[ext] theorem ext {b c : ChartFamily W} (h : ∀ {T : Site} (f : T ⟶ S) (hf : W.domain f),
    b.point f hf = c.point f hf) : b = c := by
  cases b
  cases c
  congr
  exact funext fun _ => funext fun f => funext fun hf => h f hf

theorem compatible (b : ChartFamily W) (f : T ⟶ S) (h : W.domain f) (g : U ⟶ T) :
    (b.point f h).components.pull g =
      (b.point (g ≫ f) (W.domain.downward_closed h g)).components :=
  (change_unique (transitionArrow W f h g) (push g.unop.hom (b.point f h))
    (b.point (g ≫ f) (W.domain.downward_closed h g))).mp (b.agreement f h g)

def pull (b : ChartFamily W) (f : T ⟶ S) : ChartFamily (W.restrict f) where
  point g h := b.point (g ≫ f) h
  agreement g h k := b.agreement (g ≫ f) h k

theorem unique_glue (b : ChartFamily W) :
    ∃! p : Fiber W, p.family = b := by
  obtain ⟨e,he,_⟩ := Components.glue W.cover
    (fun f h => (b.point f h).components) (fun f h g => b.compatible f h g)
  have k : Equations W e := by
    intro T f h D
    rw [he f h]
    exact (b.point f h).equation D
  let p : Fiber W := ⟨e,k⟩
  have u {T : Site} (f : T ⟶ S) (h : W.domain f) : p.chart f h = b.point f h :=
    Slice.Lifts.ext ((p.chart_components f h).trans (he f h))
  refine ⟨p,?_,?_⟩
  · exact ext u
  intro q hq
  apply Subtype.ext
  refine Components.unique W.cover _ _ fun f h => ?_
  have v : q.chart f h = b.point f h := congrArg (fun d => d.point f h) hq
  exact (q.chart_components f h).symm.trans
    ((congrArg components v).trans (he f h).symm)

end ChartFamily

def chartEquiv (W : Ambient m r S) : Fiber W ≃ ChartFamily W where
  toFun := Fiber.family
  invFun b := b.unique_glue.choose
  left_inv p := ((p.family.unique_glue.choose_spec).2 p rfl).symm
  right_inv b := (b.unique_glue.choose_spec).1

theorem chartEquiv_pull (p : Fiber W) (f : T ⟶ S) :
    chartEquiv _ (p.pull f) = (chartEquiv _ p).pull f := rfl

def singleChart (x : Local m r S) :
    Fiber (Section.single (A:=roots m r) x) ≃ Slice.Lifts (read x) :=
  (show Fiber (Section.single (A:=roots m r) x) ≃ Slice.Selection (read x) from {
    toFun p := ⟨p.val,(Equations.single x).mp p.property⟩
    invFun e := ⟨e.val,(Equations.single x).mpr e.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }).trans (Slice.normalizedPoints _).symm

theorem singleChart_components (x : Local m r S)
    (p : Fiber (Section.single (A:=roots m r) x)) :
    (singleChart x p).components = p.val :=
  components_inverse _

def along (x : Local m r S) (f : T ⟶ S) (p : Slice.Lifts (read x)) :
    Slice.Lifts (read (x.pull f)) :=
  push f.unop.hom p

omit [Fact (2 ≤ m)] in
theorem along_components (x : Local m r S) (f : T ⟶ S) (p : Slice.Lifts (read x)) :
    (along x f p).components = p.components.pull f := rfl

theorem singleChart_pull (x : Local m r S) (p : Fiber (Section.single (A:=roots m r) x))
    (f : T ⟶ S) :
    singleChart (x.pull f) (p.pull f) = along x f (singleChart x p) := by
  apply Slice.Lifts.ext
  rw [singleChart_components,along_components,singleChart_components]
  rfl

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
