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

public import LeanK6.Moduli.UniversalCurve.Representability.AtNode

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
variable (d : Data m K) (f : K →+* R) {i j k a b : Fin m}

open Data.Moving

def projected (N : Edge d) (x : R) :=
  f (attaching d N) + (f (axisValue d (upper d N) (seam d N).k) - f (attaching d N)) * x

theorem project_up (N : Edge d) (x : R) :
    eval (seam d N).ik (component d f (upper d N) (PLine.affine (projected d f N x))) =
      PLine.affine x := by
  let C := seam d N
  let V := upper d N
  have l := (high_domain d N).symm.subset
  have at0 := congrArg f (reexpress d V C.ik l (k:=C.i) (axis N).above.left)
  have at1 := congrArg f (reexpress d V C.ik l (k:=C.k) (axis N).above.right)
  rw [(screen_zero d _ _).2,map_zero,map_add,map_mul,map_sub] at at0
  rw [(screen_one d C.ik).2,map_one,map_add,map_mul,map_sub] at at1
  rw [eval_at_affine d f V C.ik l]
  apply congrArg PLine.affine
  change f (screen d C.i C.k (first V)) +
    (f (screen d C.i C.k (second V)) - f (screen d C.i C.k (first V))) *
      (f (axisValue d V C.i) + (f (axisValue d V C.k) - f (axisValue d V C.i)) * x) = x
  linear_combination (x-1) * at0 - x * at1

theorem parameter_at_node (N : Edge d) :
    projected d f N 0 = f (attaching d N) := by rw [projected,mul_zero,add_zero]

theorem high_branch (N : Edge d) (z : ((seam d N).pull f).Chart) :
    (∃ u : PLine R, point z.point = component d f (upper d N) u) ↔ z.y = 0 := by
  constructor
  · rintro ⟨u,h⟩
    have e := (((chart_rule z _ |>.mp rfl).2.symm.trans (congrArg (eval (seam d N).ij) h))).trans
      (upper_low d f N u)
    exact (Homogeneous.agree_infinity _).mp (PLine.eq.mp e)
  · intro e
    refine ⟨PLine.affine (projected d f N z.x),
      Eq.symm ((chart_rule z _).mpr ⟨project_up d f N z.x,?_⟩)⟩
    rw [e,zero_reciprocal]
    exact upper_low d f N _

theorem over_node (N : Edge d) (z : ((seam d N).pull f).Chart) :
    point z.point = junction d f N ↔ z.x = 0 ∧ z.y = 0 := by
  rw [node_origin]
  constructor
  · intro h
    have e := Seam.Chart.injective h
    rw [e]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,g⟩
    have e : z = crossing d f N := by
      cases z
      simp only at h g
      subst_vars
      rfl
    rw [e]

theorem nodal_family (N : Edge d) (x y : R)
    (hx : ∀ ⦃b⦄, b ∉ (seam d N).side → IsUnit (1 - f ((seam d N).invHigh b) * x))
    (hy : ∀ ⦃a⦄, a ∈ (seam d N).side → IsUnit (1 - f ((seam d N).low a) * y)) :
    (∃! w : Data.Curve (d.push f), eval (seam d N).ik w = PLine.affine x ∧
      eval (seam d N).ij w = reciprocal y) ↔ x * y = 0 := by
  constructor
  · rintro ⟨w,⟨h,g⟩,_⟩
    obtain ⟨p,rfl⟩ := Quotient.exists_rep w
    have e := ((seam d N).pull f).equation ((eval_finite p _ _).mp h)
      ((eval_reciprocal p _ _).mp g)
    rwa [Seam.pull_t,t_zero,map_zero] at e
  intro e
  let z : ((seam d N).pull f).Chart := {
    x := x
    y := y
    product := by rw [Seam.pull_t,t_zero,map_zero];exact e
    inside a ha := by
      rw [show ((seam d N).pull f).low a = f ((seam d N).low a) from
        (((seam d N).lower ha).push f).read_eq]
      exact hy ha
    outside b hb := by
      rw [show ((seam d N).pull f).invHigh b = f ((seam d N).invHigh b) from
        (((seam d N).upper hb).push f).read_eq]
      exact hx hb }
  exact ⟨point z.point,(chart_rule z _).mp rfl,fun w h => (chart_rule z w).mpr h⟩

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
