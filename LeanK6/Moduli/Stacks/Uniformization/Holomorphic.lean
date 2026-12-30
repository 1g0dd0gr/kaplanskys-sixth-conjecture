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

public import LeanK6.Moduli.Stacks.Uniformization.Coordinates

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
variable (D : Normal A)

variable (K : Normal B) {F : A.Orb ⥤ B.Orb}

structure Analytic (F : A.Orb ⥤ B.Orb) : Prop where
  charted : Charted F
  local_map : ∀ x : A.Orb, ∃ (y : B.Orb) (r : F.obj x ⟶ y) (φ : D.E → K.E),
    φ 0 = 0 ∧ ContDiffAt ℂ ∞ φ 0 ∧ ∀ᶠ z in 𝓝 0,
    ∃ a : B.point (F.obj (A.vertex (D.coord x z))) ⟶ K.coord y (φ z),
      F.map (D.leg x z) ≫ B.jump a = r ≫ K.leg y (φ z)

variable {D K}

theorem Analytic.lift_axis (h : D.Analytic K F) (t : b ⟶ F.obj o) (p : o ⟶ x) :
    ∃ (y : B.Orb) (q : b ⟶ y) (φ : D.E → K.E), φ 0 = 0 ∧ ContDiffAt ℂ ∞ φ 0 ∧
    ∀ᶠ z in 𝓝 0, (lift h.charted t).map (D.axis p z) = K.axis q (φ z) := by
  obtain ⟨y,r,φ,e,k,w⟩ := h.local_map x
  refine ⟨y,t ≫ F.map p ≫ r,φ,e,k,?_⟩
  filter_upwards [w] with z hz
  obtain ⟨a,ha⟩ := hz
  rw [axis,apply_lift,axis,same_iff]
  refine ⟨a,?_⟩
  erw [Functor.map_comp,Category.assoc,Category.assoc,ha]
  simp only [Category.assoc]

theorem Analytic.hol (h : D.Analytic K F) (t : b ⟶ F.obj o) :
    (D.kahler o).Hol (K.kahler b) (lift h.charted t).map := by
  intro u
  let v := (lift h.charted t).map u
  obtain ⟨y,q,φ,e,k,w⟩ := h.lift_axis t (pick u).path
  have j := w.self_of_nhds
  rw [D.axis_zero,picked,e] at j
  have eq : K.axis (pick v).path 0 = K.axis q 0 := ((K.kahler b).centre v).trans j
  obtain ⟨ψ,N,op,m,_,e',a,_,hψ,_⟩ := K.overlap (K.zero _) (K.zero _) eq
  have r : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [e] using k.continuousAt.tendsto
  refine ⟨ψ ∘ φ,ContDiffAt.comp 0 (by rw [e]; exact a.contDiffAt (op.mem_nhds m)) k,
    by rw [Function.comp_apply,e,e'],?_⟩
  filter_upwards [w,r.eventually (op.mem_nhds m)] with z hz a
  exact hz.trans (hψ _ a)

def Analytic.realize (h : D.Analytic K F) (t : b ⟶ F.obj o) :
    (D.presentation o).StackLift (K.presentation b) F :=
  stackLift (s:=D.model o) (r:=K.model b) h.charted t (h.hol t)

end Normal

end LeanK6.Divisibility.Uniformization
end

