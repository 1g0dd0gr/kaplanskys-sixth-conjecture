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

public import LeanK6.Moduli.Stacks.Uniformization.Sections

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}


open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable {D : Normal A} {K : Normal B} {F G : A.Orb ⥤ B.Orb}

structure Branch (D : Normal A) (K : Normal B) (F : A.Orb ⥤ B.Orb) (x : A.Orb) where
  point : B.Orb
  arrow : F.obj x ⟶ point
  φ : D.E → K.E
  centre : φ 0 = 0
  hol : ContDiffAt ℂ ∞ φ 0
  nearby : ∀ᶠ z in 𝓝 0,
    ∃ a : B.point (F.obj (A.vertex (D.coord x z))) ⟶ K.coord point (φ z),
      F.map (D.leg x z) ≫ B.jump a = arrow ≫ K.leg point (φ z)

theorem analytic_iff : D.Analytic K F ↔ Charted F ∧ ∀ x, Nonempty (Branch D K F x) := by
  constructor
  · intro h
    refine ⟨h.charted,fun x => ?_⟩
    obtain ⟨y,r,φ,e,d,n⟩ := h.local_map x
    exact ⟨⟨y,r,φ,e,d,n⟩⟩
  · rintro ⟨k,t⟩
    refine ⟨k,fun x => ?_⟩
    obtain ⟨b⟩ := t x
    exact ⟨b.point,b.arrow,b.φ,b.centre,b.hol,b.nearby⟩

def Hol.branch {f : A.Map B} (h : D.Hol K f) (x : A.Orb) : Branch D K f.induced x where
  point := f.induced.obj x
  arrow := 𝟙 _
  φ := (h.germ x).φ
  centre := h.zero x
  hol := h.smooth x
  nearby := by
    filter_upwards [h.map x] with z hz
    obtain ⟨a,j⟩ := hz
    exact ⟨a,j.trans (Category.id_comp _).symm⟩

variable (E : LocalSystem B.Orb)

namespace Branch

variable (w : Branch D K F x)

def tangent := fderiv ℂ w.φ 0

theorem differential :
    HasFDerivAt w.φ (w.tangent.restrictScalars ℝ) 0 :=
  ((w.hol.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)

theorem change (b : E.Z) (n : Normalized E b) :
    ∀ᶠ z in 𝓝 0, D.potential (E.pull F) (E.pullZ F b) x z =
      b.val _ _ w.arrow + E.T w.arrow (K.potential E b w.point (w.φ z)) := by
  filter_upwards [w.nearby] with z hz
  obtain ⟨a,e⟩ := hz
  have u := congrArg (b.val _ _) e
  erw [b.property _ _ _ (F.map (D.leg x z)) (B.jump a),n a,map_zero,add_zero,
    b.property _ _ _ w.arrow (K.leg w.point (w.φ z))] at u
  exact u

theorem evaluate (b : E.Z) (n : Normalized E b) (reg : K.RegularForm E b) (v : D.E) :
    D.differential (E.pull F) (E.pullZ F b) x v =
      E.T w.arrow (K.differential E b w.point (w.tangent v)) := by
  have h := (reg w.point).pre w.centre w.differential.differentiableAt
  have t := h.2 v
  rw [w.differential.fderiv] at t
  exact (h.1.post (E.T w.arrow) (b.val _ _ w.arrow)
    (g:=D.potential (E.pull F) (E.pullZ F b) x) (w.change E b n)).2 v |>.trans
      (congrArg (E.T w.arrow) t)

end Branch

end Normal

end LeanK6.Divisibility.Uniformization
end

