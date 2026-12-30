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

public import LeanK6.Moduli.Stacks.Uniformization.Holomorphic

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

variable (K : Normal B) (F : A.Map B)

theorem respects : Charted F.induced := by
  intro x y f h
  obtain ⟨a,rfl⟩ := h
  exact ⟨F.base.map a,F.map_jump a⟩

def ByCharts : Prop :=
  ∀ x : A.Orb, ∃ (y : B.Orb) (φ : D.E → K.E) (N : Set D.E), IsOpen N ∧ 0 ∈ N ∧
    φ 0 = 0 ∧ ContDiffAt ℂ ∞ φ 0 ∧
    Nonempty (Changes B (K.coord y) (F.onPoints.comp (D.coord x)) N φ)

def Hol : Prop :=
  ∀ p : A.Obj, ∃ φ : D.E → K.E, φ 0 = 0 ∧ ContDiffAt ℂ ∞ φ 0 ∧
    ∀ᶠ z in 𝓝 0, F.base.obj (D.c p z) = K.c (F.base.obj p) (φ z)

theorem trivial_arrow {p q : A.Obj} (h : p = q) :
    (⟨p,q,eqToHom h⟩ : Orbifold.Arrow A.Obj) = ⟨q,q,𝟙 q⟩ := by
  subst p
  rfl

variable {D K F}

theorem Hol.charts (h : D.Hol K F) : D.ByCharts K F := by
  intro x
  obtain ⟨φ,m,c,w⟩ := h (A.point x)
  have n : ∀ᶠ z in 𝓝 0, ContinuousAt φ z :=
    ((c.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ k => k.continuousAt
  obtain ⟨δ,d,t⟩ := Metric.eventually_nhds_iff_ball.mp (w.and n)
  let N := ball (0 : D.E) δ
  let η := F.onPoints.comp (D.coord x)
  let ξ := K.c (F.base.obj (A.point x))
  have e (z : D.E) (hz : z ∈ N) : ξ (φ z) = η z := (t z hz).1.symm
  refine ⟨F.induced.obj x,φ,N,isOpen_ball,mem_ball_self d,m,c,⟨⟨
    (convex_ball (0:D.E) _).isPathConnected ⟨0,mem_ball_self d⟩,
    fun z hz => (t z hz).2.continuousWithinAt,fun z hz => eqToHom (e z hz),?_⟩⟩⟩
  exact (B.unit.comp (η.continuous.comp continuous_subtypeVal)).congr
    (fun z => (trivial_arrow (e z.val z.property)).symm)

theorem map_leg (D : Normal A) (F : A.Map B) (x : A.Orb) (z : D.E) :
    F.induced.map (D.leg x 0) ≫ (chart (A:=B) (F.onPoints.comp (D.coord x))).edge 0 z =
      F.induced.map (D.leg x z) := by
  rw [← chart_image F (D.coord x) 0 z]
  exact (F.induced.map_comp _ _).symm.trans (congrArg F.induced.map (D.leg_add _ _ _))


theorem ByCharts.analytic (h : D.ByCharts K F) : D.Analytic K F.induced := by
  refine ⟨respects F,fun x => ?_⟩
  obtain ⟨y,φ,N,op,m,e,c,⟨a⟩⟩ := h x
  let r := F.induced.map (D.leg x 0) ≫ inv (B.jump (a.app 0 m)) ≫ inv (K.leg y (φ 0))
  refine ⟨y,r,φ,e,c,?_⟩
  filter_upwards [op.mem_nhds m] with z hz
  refine ⟨Groupoid.inv (a.app z hz),?_⟩
  apply (cancel_mono (B.jump (a.app z hz))).mp
  have j : B.jump (Groupoid.inv (a.app z hz)) ≫ B.jump (a.app z hz) = 𝟙 _ := by
    rw [← B.jump_comp,Groupoid.inv_comp,B.jump_id]
  erw [Category.assoc,j,Category.comp_id,← K.leg_add y (φ 0) (φ z)]
  unfold r
  simp only [Category.assoc,IsIso.inv_hom_id_assoc]
  erw [a.square m hz,IsIso.inv_hom_id_assoc]
  exact (map_leg D F x z).symm

theorem Hol.analytic (h : D.Hol K F) : D.Analytic K F.induced := h.charts.analytic

end Normal

end LeanK6.Divisibility.Uniformization
end

