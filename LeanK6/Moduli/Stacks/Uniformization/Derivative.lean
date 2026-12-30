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

public import LeanK6.Moduli.Stacks.Uniformization.OneForm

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

variable {D} {K : Normal B} {F : A.Map B}

namespace Hol
variable (h : D.Hol K F)

def germ (x : A.Orb) : Change B (F.onPoints.comp (D.coord x)) (K.coord (F.induced.obj x)) 0 :=
  (h.tangent (A.point x)).choose

theorem zero (x : A.Orb) : (h.germ x).φ 0 = 0 := (h.tangent (A.point x)).choose_spec.1

theorem smooth (x : A.Orb) : ContDiffAt ℂ ∞ (h.germ x).φ 0 :=
  (h.tangent (A.point x)).choose_spec.2.1

def tangentMap (x : A.Orb) := fderiv ℂ (h.germ x).φ 0

theorem tangent_unique (x : A.Orb) {φ : D.E → K.E} (m : φ 0 = 0) (c : ContinuousAt φ 0)
    (r : ∀ᶠ z in 𝓝 0, F.base.obj (D.coord x z) = K.coord (F.induced.obj x) (φ z)) :
    h.tangentMap x = fderiv ℂ φ 0 := by
  let U := K.domain (F.induced.obj x)
  have n : U ∈ 𝓝 0 := ball_mem_nhds _ (K.pos _)
  have e : (h.germ x).φ =ᶠ[𝓝 0] φ := by
    have k := (h.smooth x).continuousAt.tendsto
    have k' := c.tendsto
    rw [h.zero] at k
    rw [m] at k'
    filter_upwards [(h.tangent (A.point x)).choose_spec.2.2.1,r,k.eventually n,k'.eventually n]
      with z h₁ h₂ a b
    exact congrArg Subtype.val ((K.embedding (F.base.obj (A.point x))).injective
      (a₁:=⟨_,a⟩) (a₂:=⟨_,b⟩) (h₁.symm.trans h₂))
  exact e.fderiv_eq

theorem differential (x : A.Orb) :
    HasFDerivAt (h.germ x).φ ((h.tangentMap x).restrictScalars ℝ) 0 :=
  ((h.smooth x).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ

theorem first (x : A.Orb) :
    F.induced.map (D.leg x 0) ≫ B.jump (h.germ x).base =
      K.leg (F.induced.obj x) ((h.germ x).φ 0) := by
  suffices ∀ z : K.E, z = 0 → ∀ e : F.base.obj (D.coord x 0) = K.coord (F.induced.obj x) z,
      F.induced.map (D.leg x 0) ≫ B.jump (eqToHom e) = K.leg (F.induced.obj x) z by
    obtain ⟨e,k⟩ := (h.tangent (A.point x)).choose_spec.2.2.2
    unfold germ
    rw [k]
    exact this _ (h.zero x) e
  rintro _ rfl e
  erw [D.leg_zero,K.leg_zero,F.map_jump,← B.jump_comp,ref,eqToHom_map,eqToHom_trans]
  rfl

theorem map (x : A.Orb) :
    ∀ᶠ z in 𝓝 0, ∃ a : F.base.obj (D.coord x z) ⟶ K.coord (F.induced.obj x) ((h.germ x).φ z),
      F.induced.map (D.leg x z) ≫ B.jump a = K.leg (F.induced.obj x) ((h.germ x).φ z) := by
  let f := h.germ x
  filter_upwards [segment_small f.near,f.near] with z m n
  refine ⟨f.arrow z n,?_⟩
  erw [← map_leg D F,Category.assoc,f.square _ m n,← Category.assoc,h.first,K.leg_add]

end Hol

end Normal

end LeanK6.Divisibility.Uniformization
end

