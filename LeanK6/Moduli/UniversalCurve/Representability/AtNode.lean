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

public import LeanK6.Moduli.UniversalCurve.Components.TreeOfLines
public import LeanK6.Moduli.RootStacks.Fibers.NodeTangent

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

def seam (N : Edge d) := Seam.ofTree (adapted d) N

theorem high_domain (N : Edge d) :
    domain d (seam d N).i (seam d N).k = (upper d N).val :=
  (fork_domain d (seam d N).ik).unique (axis N).above

theorem low_domain (N : Edge d) :
    domain d (seam d N).i (seam d N).j = N.val.val := coordinate_domain d N.val

theorem t_zero (N : Edge d) : (seam d N).t = 0 := by
  let C := seam d N
  have l : domain d C.i C.j ⊂ domain d C.i C.k := by
    rw [low_domain d N,high_domain d N]
    exact ascend d N
  exact C.parameter.unique (show d.Reads C.i C.j C.k 0 by
    rw [Data.Reads,zero_mul]; exact vanishes d C.ik C.ij l)

theorem smoothing_node (N : Edge d) : ((seam d N).pull f).smoothing = 0 := by
  rw [Seam.smoothing_eq,Seam.pull_t,t_zero,map_zero]

def reciprocal (u : R) : PLine R := PLine.mk ⟨1,u,isCoprime_one_left⟩

theorem zero_reciprocal : reciprocal (0 : R) = PLine.infinity := rfl

theorem eval_reciprocal {q : Data m R} (p : Data.Moving q) (h : i ≠ j) (u : R) :
    eval h (point p) = reciprocal u ↔ p.ReciprocalAt i j u := by
  rw [eval_point,reciprocal,PLine.eq,Homogeneous.Agree,ReciprocalAt,coordinate]
  simp only [one_mul,mul_comm,eq_comm]

theorem chart_rule {q : Data m R} {C : Seam q} (z : C.Chart) (w : Data.Curve q) :
    w = point z.point ↔
      eval C.ik w = PLine.affine z.x ∧ eval C.ij w = reciprocal z.y := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep w
  exact point_eq.trans ((z.iff_point p).trans (and_congr
    (eval_finite p C.ik z.x).symm (eval_reciprocal p C.ij z.y).symm))

def crossing (N : Edge d) : ((seam d N).pull f).Chart where
  x := 0
  y := 0
  product := by rw [Seam.pull_t,t_zero,map_zero,mul_zero]
  inside _ _ := by simp
  outside _ _ := by simp

theorem lower_high (N : Edge d) (z : PLine R) :
    eval (seam d N).ik (component d f N.val z) = PLine.affine 0 := by
  have l : N.val.val ⊂ domain d (seam d N).i (seam d N).k :=
    (high_domain d N).symm ▸ ascend d N
  rw [eval_strict d f N.val z _ l]
  change PLine.affine (f (screen d (first N.val) (seam d N).k (first N.val))) = _
  rw [(screen_zero d _ _).2,map_zero]

theorem upper_low (N : Edge d) (z : PLine R) :
    eval (seam d N).ij (component d f (upper d N) z) = PLine.infinity :=
  seen_outside d f (V:=upper d N) (W:=N.val) (ascend d N).2 z

theorem node_origin (N : Edge d) :
    junction d f N = point (crossing d f N).point :=
  (chart_rule _ _).mpr ⟨lower_high d f N _,at_component d f N.val _⟩

theorem low_branch (N : Edge d) (z : ((seam d N).pull f).Chart) :
    (∃ u : PLine R, point z.point = component d f N.val u) ↔ z.x = 0 := by
  constructor
  · rintro ⟨u,h⟩
    apply PLine.affine_injective
    exact ((chart_rule z _ |>.mp rfl).1.symm.trans (congrArg (eval (seam d N).ik) h)).trans
      (lower_high d f N u)
  · intro e
    refine ⟨reciprocal z.y,Eq.symm ((chart_rule z _).mpr ⟨?_,at_component d f N.val _⟩)⟩
    rw [e]
    exact lower_high d f N _

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
