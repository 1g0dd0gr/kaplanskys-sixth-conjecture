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

public import LeanK6.Moduli.Stacks.GeneralForms.Weighted
public import LeanK6.Moduli.Stacks.GeneralForms.Contraction
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms



namespace Teardrop
open Orbifold.WeightedLine
open scoped unitInterval

def hub : Obj := ⟨1,1,Or.inl one_ne_zero⟩

def axis (b : Bool) : C(Obj,ℂ) :=
  if b then ⟨Obj.u,(continuous_induced_dom (f:=WeightedLine.coords)).fst⟩
  else ⟨Obj.v,(continuous_induced_dom (f:=WeightedLine.coords)).snd⟩

def region (b : Bool) := {x : Obj | axis b x ≠ 0}

theorem region_open (b : Bool) : IsOpen (region b) :=
  isOpen_ne_fun (axis b).continuous continuous_const

theorem hub_in (b : Bool) : hub ∈ region b := by cases b <;> exact one_ne_zero

def endLine (b : Bool) : C(ℂ,Obj) :=
  if b then disk else
    ⟨fun z => ⟨1,z,Or.inl one_ne_zero⟩,continuous_induced_rng.mpr
      (continuous_const.prodMk continuous_id)⟩

def inclusion (b : Bool) : C(region b,Obj) := ⟨Subtype.val,continuous_subtypeVal⟩

def line (b : Bool) : C(region b,Obj) := (endLine b).comp ((axis b).comp (inclusion b))

def deformation : ∀ b : Bool, (inclusion b).Homotopy (line b)
  | true => {
      toFun := fun t => ⟨t.2.val.u,(1-t.1.val) * t.2.val.v + t.1.val,Or.inl t.2.property⟩
      continuous_toFun := by
        apply continuous_induced_rng.mpr
        have k := ((continuous_induced_dom (f:=WeightedLine.coords)).comp
          (inclusion true).continuous).comp (continuous_snd (X:=I))
        have w := Complex.continuous_ofReal.comp (continuous_subtypeVal.comp (continuous_fst
          (Y:=region true) (X:=I)))
        exact k.fst.prodMk (((continuous_const.sub w).mul k.snd).add w)
      map_zero_left := by intro x; refine Obj.ext rfl ?_; simp [inclusion]
      map_one_left := by intro x; refine Obj.ext rfl ?_; simp [line,endLine,disk] }
  | false => {
      toFun := fun t => ⟨(1-t.1.val) * t.2.val.u + t.1.val,t.2.val.v,Or.inr t.2.property⟩
      continuous_toFun := by
        apply continuous_induced_rng.mpr
        have k := ((continuous_induced_dom (f:=WeightedLine.coords)).comp
          (inclusion false).continuous).comp (continuous_snd (X:=I))
        have w := Complex.continuous_ofReal.comp (continuous_subtypeVal.comp (continuous_fst
          (Y:=region false) (X:=I)))
        exact (((continuous_const.sub w).mul k.fst).add w).prodMk k.snd
      map_zero_left := by intro x; refine Obj.ext ?_ rfl; simp [inclusion]
      map_one_left := by intro x; refine Obj.ext ?_ rfl; simp [line,endLine] }

def tip (b : Bool) : atlas.vertex (endLine b 1) ⟶ atlas.vertex hub := by
  cases b <;> exact 𝟙 _

def exitPath (b : Bool) (x : region b) : atlas.vertex x.val ⟶ atlas.vertex hub :=
  atlas.segment ⟦(deformation b).evalAt x⟧ ≫
    (chart (A:=atlas) (endLine b)).edge (axis b x) 1 ≫ tip b

theorem exit_hub (b : Bool) : exitPath b ⟨hub,hub_in b⟩ = 𝟙 _ := by
  have h (p : Path hub hub) (e : ∀ t, p t = hub) :
      atlas.segment ⟦p⟧ = 𝟙 (atlas.vertex hub) := by
    rw [show p = Path.refl hub from Path.ext (funext e)]
    exact atlas.segment_refl _
  have e (q : C(ℂ,Obj)) : (chart (A:=atlas) q).edge 1 1 = 𝟙 _ :=
    (chart (A:=atlas) q).refl _
  cases b
  · have a : atlas.segment ⟦(deformation false).evalAt ⟨hub,hub_in false⟩⟧ = 𝟙 _ :=
      h _ (fun t => Obj.ext (by change (1-(t.val:ℂ))*1 + t.val = 1; rw [mul_one,sub_add_cancel]) rfl)
    unfold exitPath
    erw [a,e,Category.id_comp,Category.id_comp]
    rfl
  · have a : atlas.segment ⟦(deformation true).evalAt ⟨hub,hub_in true⟩⟧ = 𝟙 _ :=
      h _ (fun t => Obj.ext rfl (by change (1-(t.val:ℂ))*1 + t.val = 1; rw [mul_one,sub_add_cancel]))
    unfold exitPath
    erw [a,e,Category.id_comp,Category.id_comp]
    rfl

end Teardrop


end LeanK6.Divisibility.GeneralForms
end
