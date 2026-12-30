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

public import LeanK6.Moduli.Stacks.Uniformization.Invariant
public import LeanK6.Moduli.Stacks.GeneralForms.Detection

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

theorem recenter (p : A.Obj) {z : D.E} (hz : z ∈ ball 0 (D.r p)) :
    let y := A.vertex (D.c p z)
    ∃ φ : D.E → D.E, φ z = 0 ∧ ContDiffAt ℂ ∞ φ z ∧
      ∀ᶠ t in 𝓝 z, ∃ a : D.coord y (φ t) ⟶ D.c p t,
        D.leg y (φ t) ≫ A.jump a = (chart (A:=A) (D.c p)).edge z t := by
  let y := A.vertex (D.c p z)
  obtain ⟨φ,N,m,d,e,k,o,_,c,_⟩ :=
    D.change (A.point y) p 0 (D.zero y) z hz (Groupoid.inv (D.ref y))
  refine ⟨φ,e,c.contDiffAt (o.mem_nhds m),?_⟩
  have i : D.leg y (φ z) ≫ A.jump (d.app z m) = 𝟙 y := by
    suffices ∀ u : D.E, u = 0 → ∀ f : D.coord y u ⟶ D.c p z,
        HEq f (Groupoid.inv (D.ref y)) → D.leg y u ≫ A.jump f = 𝟙 y from this _ e _ k
    rintro _ rfl f h
    have w : f = Groupoid.inv (D.ref y) := eq_of_heq h
    rw [w,leg_zero,← A.jump_comp,Groupoid.comp_inv,A.jump_id]
    rfl
  filter_upwards [o.mem_nhds m] with t ht
  have a := d.move m ht i
  erw [D.leg_add,Category.id_comp] at a
  exact ⟨_,a⟩

variable (E : LocalSystem A.Orb) (b : E.Z) (n : Normalized E b) (h : D.RegularForm E b)
include n h in
theorem chart_value (p : A.Obj) {z : D.E} (hz : z ∈ ball 0 (D.r p)) :
    (chart (A:=A) (D.c p)).RegularAt E b z ∧
      ∃ t : D.E →L[ℂ] D.E, ∀ v, (chart (A:=A) (D.c p)).form E b z v =
        D.differential E b (A.vertex (D.c p z)) (t v) := by
  obtain ⟨φ,d,k,r⟩ := D.recenter p hz
  let y := A.vertex (D.c p z)
  have eq : (chart (A:=A) (D.c p)).potential E b z =ᶠ[𝓝 z] D.potential E b y ∘ φ := by
    filter_upwards [r] with t ht
    obtain ⟨g,w⟩ := ht
    change b.val _ _ ((chart (A:=A) (D.c p)).edge z t) = b.val _ _ (D.leg y (φ t))
    erw [← w,b.property _ _ _ (D.leg y (φ t)) (A.jump g),n g,map_zero (E.T _),add_zero]
  have f := (k.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  obtain ⟨j,q⟩ := (h y).pre d f.differentiableAt
  refine ⟨j.congr eq,fderiv ℂ φ z,fun v => ?_⟩
  unfold Plot.form
  rw [derivative_congr eq]
  have l := q v
  rw [f.fderiv] at l
  exact l

end Normal

end LeanK6.Divisibility.Uniformization
end

