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

public import LeanK6.Moduli.UniversalCurve.LineBundles.Line

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Components
open Data.Field
variable {m : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable (d : Data m K) (f : K →+* R) (D : Distance m)

def median : Vtx d := ⟨domain d D.a D.b,(fork_domain d D.ne).vertex⟩

theorem median_surjective : Function.Surjective (median d) := by
  intro V
  exact ⟨⟨first V,second V,(anchors V).ne⟩,Subtype.ext (coordinate_domain d V)⟩

def readAxis (z : PLine R) := eval D.ne (component d f (median d D) z)

def intercept := f (screen d D.a D.b (first (median d D)))
def slope := f (screen d D.a D.b (second (median d D))) - intercept d f D

theorem invertible : IsUnit (slope d f D) := by
  rw [slope,intercept,← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (separated d (median d D) D.ne rfl).symm)).map f

theorem readAxis_eq (p q : Homogeneous R) :
    readAxis d f D (PLine.mk p) = PLine.mk q ↔
      (intercept d f D * p.den + slope d f D * p.num) * q.den = q.num * p.den := by
  rw [readAxis,component_mk,eval_point,PLine.eq]
  change (raw d f (median d D) p D.a D.b).1 * q.den =
    q.num * (raw d f (median d D) p D.a D.b).2 ↔ _
  rw [raw_self d f (median d D) p (i:=D.a) (j:=D.b) rfl]
  rfl

theorem readAxis_injective : Function.Injective (readAxis d f D) := by
  intro x y k
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  obtain ⟨q,rfl⟩ := Quotient.exists_rep y
  apply PLine.eq.mpr
  change readAxis d f D (PLine.mk p) = readAxis d f D (PLine.mk q) at k
  rw [readAxis,readAxis,component_mk,component_mk,eval_point,eval_point,PLine.eq] at k
  change (raw d f (median d D) p D.a D.b).1 * (raw d f (median d D) q D.a D.b).2 =
    (raw d f (median d D) q D.a D.b).1 * (raw d f (median d D) p D.a D.b).2 at k
  rw [raw_self d f (median d D) p (i:=D.a) (j:=D.b) rfl,
    raw_self d f (median d D) q (i:=D.a) (j:=D.b) rfl] at k
  unfold Homogeneous.Agree
  apply (invertible d f D).mul_right_cancel
  unfold slope intercept
  linear_combination k

theorem readAxis_surjective : Function.Surjective (readAxis d f D) := by
  intro z
  obtain ⟨q,rfl⟩ := Quotient.exists_rep z
  let a := intercept d f D
  let b := slope d f D
  have u : IsUnit b := invertible d f D
  let p : Homogeneous R := ⟨q.num - a * q.den,b * q.den,by
    obtain ⟨x,y,t⟩ := q.coprime
    refine ⟨x,(y + x * a) * ↑u.unit⁻¹,?_⟩
    linear_combination t + (y + x*a)*q.den*u.val_inv_mul⟩
  exact ⟨PLine.mk p,(readAxis_eq d f D p q).mpr (by dsimp [p,a,b]; ring)⟩

def turn : PLine R ≃ PLine R :=
  Equiv.ofBijective (readAxis d f D) ⟨readAxis_injective d f D,readAxis_surjective d f D⟩

theorem turn_map (g : R →+* S) (z : PLine R) :
    PLine.map g ((turn d f D).symm z) = (turn d (g.comp f) D).symm (PLine.map g z) := by
  apply (turn d (g.comp f) D).injective
  rw [Equiv.apply_symm_apply]
  change eval D.ne (component d (g.comp f) (median d D) (PLine.map g _)) = _
  rw [← component_map,eval_map]
  exact congrArg (PLine.map g) ((turn d f D).apply_symm_apply z)

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
