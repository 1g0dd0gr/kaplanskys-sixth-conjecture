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

public import LeanK6.Moduli.Stacks.StackMaps.Arrows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff
open Orbifold

theorem ArrowTable.continuous_app {A D Z : Presentation} {W : Affine}
    {p : Regular W (A.U.prod D.U)} (r : ArrowTable A D Z W p)
    {T : Type} [TopologicalSpace T] {u v : T → W.C} {a : T → A.R.C} {d : T → D.R.C}
    (hu : Continuous u) (hv : Continuous v) (ha : Continuous a) (hd : Continuous d)
    (h : ∀ t, Affine.pair (A.s.map (a t)) (D.s.map (d t)) = p.map (u t))
    (k : ∀ t, Affine.pair (A.t.map (a t)) (D.t.map (d t)) = p.map (v t)) :
    Continuous (fun t => r.app (u t) (v t) (a t) (d t) (h t) (k t)) := by
  let w (t : T) := Sum.elim (Sum.elim (u t).val (v t).val) (Sum.elim (a t).val (d t).val)
  have hw : Continuous w := by
    refine continuous_pi fun j => ?_
    rcases j with (i|i)|(i|i)
    · exact (continuous_apply i).comp hu.subtypeVal
    · exact (continuous_apply i).comp hv.subtypeVal
    · exact (continuous_apply i).comp ha.subtypeVal
    · exact (continuous_apply i).comp hd.subtypeVal
  exact (continuous_pi fun j =>
    (PolynomialData.smooth (d:=∞) (r.pol j)).continuous.comp hw).subtype_mk _

open CategoryTheory
open scoped CategoryTheory.Prod

namespace Morphism

variable {A D Z : Presentation} (f : Morphism A D Z)
  {i j l x y z : A.Obj × D.Obj}

abbrev inputs (i j : A.Obj × D.Obj) :=
  {a : Orbifold.Arrow (ChartMaps.product A.atlas D.atlas).Obj //
    a.src ∈ f.U i ∧ a.tgt ∈ f.U j}

theorem continuous (i j : A.Obj × D.Obj) :
    Continuous (fun a : f.inputs i j =>
      (⟨_,_,f.arrow a.property.1 a.property.2 a.val.hom⟩ : Orbifold.Arrow Z.Obj)) := by
  have hs : Continuous (fun a : f.inputs i j => (⟨a.val.src,a.property.1⟩ : f.U i)) :=
    ((ChartMaps.product A.atlas D.atlas).source.comp continuous_subtypeVal).subtype_mk _
  have ht : Continuous (fun a : f.inputs i j => (⟨a.val.tgt,a.property.2⟩ : f.U j)) :=
    ((ChartMaps.product A.atlas D.atlas).target.comp continuous_subtypeVal).subtype_mk _
  let _ : TopologicalSpace (Orbifold.Arrow (A.atlas.Obj × D.atlas.Obj)) :=
    (ChartMaps.product A.atlas D.atlas).arrows
  have ha : Continuous (fun a : f.inputs i j => ChartMaps.pair A.atlas D.atlas a.val) :=
    (continuous_induced_dom (f:=ChartMaps.pair A.atlas D.atlas)).comp continuous_subtypeVal
  apply (Z.continuous_arrows _).mpr
  exact f.r.continuous_app ((f.sectionAt i).continuous.comp hs)
    ((f.sectionAt j).continuous.comp ht) (A.continuous_code.comp ha.fst)
    (D.continuous_code.comp ha.snd) (fun a => f.start a.property.1 a.val.hom)
    (fun a => f.stop a.property.2 a.val.hom)

def localMap : ChartMaps.LocalMap (ChartMaps.product A.atlas D.atlas) Z.atlas where
  U := f.U
  mem := f.mem
  op := f.op
  simple := f.simple
  obj := f.obj
  arrow := f.arrow
  unit := f.unit
  comp := f.comp
  continuous := f.continuous

def extension (i : A.Obj × D.Obj) : ((A.U.prod D.U).I → ℂ) → Z.U.I → ℂ :=
  f.z.ambient ∘ (f.branch i).g

theorem extension_smooth (h : x ∈ f.localMap.U i) :
    ContDiffAt ℂ ∞ (f.extension i) (base A D x).val :=
  f.z.contDiff.contDiffAt.comp _ ((f.branch i).smooth _ (f.inside h))

theorem extension_eq (h : x ∈ f.localMap.U i) :
    (Z.point (f.localMap.obj i ⟨x,h⟩)).val = f.extension i (base A D x).val :=
  congrArg f.z.ambient ((f.branch i).eq _ (f.inside h))

def slice (i : A.Obj × D.Obj) (d : D.Obj) : (A.U.I → ℂ) → Z.U.I → ℂ :=
  fun u => f.extension i (Sum.elim u (D.point d).val)

theorem slice_smooth {x : A.Obj} {d : D.Obj} (h : (x,d) ∈ f.localMap.U i) :
    ContDiffAt ℂ ∞ (f.slice i d) (A.point x).val := by
  have s : ContDiff ℂ ∞ (fun u : A.U.I → ℂ => Sum.elim u (D.point d).val) := by
    refine contDiff_pi.mpr fun j => ?_
    cases j with
    | inl a => exact contDiff_apply ℂ (fun _ : A.U.I => ℂ) a
    | inr a => exact contDiff_const
  exact (f.extension_smooth h).comp (f:=fun u : A.U.I → ℂ => Sum.elim u (D.point d).val)
    (A.point x).val s.contDiffAt

theorem slice_eq {x : A.Obj} {d : D.Obj} (h : (x,d) ∈ f.localMap.U i) :
    (Z.point (f.localMap.obj i ⟨(x,d),h⟩)).val = f.slice i d (A.point x).val := f.extension_eq h

end Morphism
end LeanK6.Divisibility.Algebraic
end
