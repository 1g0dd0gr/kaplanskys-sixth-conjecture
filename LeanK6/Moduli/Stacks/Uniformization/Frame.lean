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

public import LeanK6.Moduli.Stacks.Uniformization.Equation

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

structure Frame {x y : A.Orb} (a : A.point x ⟶ A.point y) where
  φ : D.E → D.E
  U : Set D.E
  near : U ∈ 𝓝 0
  centred : φ 0 = 0
  smooth : ContDiffAt ℂ ∞ φ 0
  arrows : Changes A (D.coord x) (D.coord y) U φ
  edge : D.leg x (φ 0) ≫ A.jump (arrows.app 0 (mem_of_mem_nhds near)) =
    A.jump a ≫ D.leg y 0

theorem frame {x y : A.Orb} (a : A.point x ⟶ A.point y) : Nonempty (D.Frame (x:=x) (y:=y) a) := by
  let b := Groupoid.inv (D.ref x) ≫ a ≫ D.ref y
  obtain ⟨φ,N,m,d,e,g,o,_,c,_⟩ :=
    D.change (A.point x) (A.point y) 0 (D.zero _) 0 (D.zero _) b
  refine ⟨⟨φ,N,o.mem_nhds m,e,c.contDiffAt (o.mem_nhds m),d,?_⟩⟩
  suffices ∀ z : D.E, z = 0 → ∀ u : D.coord x z ⟶ D.coord y 0, HEq u b →
      D.leg x z ≫ A.jump u = A.jump a ≫ D.leg y 0 from this _ e _ g
  rintro _ rfl u h
  have s : u = b := eq_of_heq h
  rw [s,leg_zero,leg_zero,← A.jump_comp,← A.jump_comp]
  unfold b
  rw [← Category.assoc,Groupoid.comp_inv,Category.id_comp]

variable {D} {a : A.point x ⟶ A.point y}

namespace Frame
variable (r : D.Frame (x:=x) (y:=y) a)

def tangent := fderiv ℂ r.φ 0

theorem moves {z} (m : z ∈ r.U) :
    D.leg x (r.φ z) ≫ A.jump (r.arrows.app z m) = A.jump a ≫ D.leg y z := by
  have h := r.arrows.move _ m r.edge
  erw [Category.assoc (A.jump a),D.leg_add,D.leg_add] at h
  exact h

theorem differentiable :
    HasFDerivAt r.φ (r.tangent.restrictScalars ℝ) 0 :=
  (r.smooth.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ

end Frame

end Normal

end LeanK6.Divisibility.Uniformization
end

