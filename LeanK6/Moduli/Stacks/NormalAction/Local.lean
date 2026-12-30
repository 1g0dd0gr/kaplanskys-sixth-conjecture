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

public import LeanK6.Moduli.Stacks.NormalAction.Slice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


namespace Manifold
variable (X : Manifold)

variable {X} {p q : X.Obj} {x y : X.E} {U : Set X.E} {φ : X.E → X.E}

def moveChart (g : X.M.group) (k : IsPathConnected U) (h : ContinuousOn φ U)
    (e : ∀ z ∈ U, g • X.plane q.val z = X.plane p.val (φ z)) :
    Changes X.atlas (X.axis p) (X.axis q) U φ where
  path := k
  cont := h
  app z hz := ⟨g,e z hz⟩
  continuous := by
    exact (Action.continuous_arrows X.M _).mpr
      ⟨(X.axis p).continuous.comp (continuousOn_iff_continuous_domRestrict.mp h),
       (X.axis q).continuous.comp continuous_subtypeVal,IsLocallyConstant.const g⟩

theorem moveChart_app (f : X.axis p x ⟶ X.axis q y) (k : IsPathConnected U)
    (h : ContinuousOn φ U) (e : ∀ z ∈ U, f.val • X.plane q.val z = X.plane p.val (φ z))
    (m : y ∈ U) (t : φ y = x) : HEq ((moveChart f.val k h e).app y m) f := by
  subst x
  exact heq_of_eq (Subtype.ext rfl)

variable (X)

theorem small_motion (p : X.Obj) {x y : X.E} (a : x ∈ X.disc p) (b : y ∈ X.disc p)
    (f : X.axis p x ⟶ X.axis p y) :
    ∃ T : X.turns p.val, ∃ d : Changes X.atlas (X.axis p) (X.axis p) (X.disc p) T.val,
      T.val y = x ∧ HEq (d.app y b) f := by
  let s := X.size p.val
  have m := s.fixed x a y b f.val f.property
  let T := (X.linear p.val f.val m).val
  have e (z) (hz : z ∈ X.disc p) : f.val • X.plane p.val z = X.plane p.val (T z) := by
    rw [s.eq z hz,s.eq (T z) (by simpa [disc,s,mem_ball_zero_iff] using hz)]
    exact s.turns z hz _ m
  have hy : T y ∈ X.disc p := by simpa [disc,mem_ball_zero_iff] using b
  have w : T y = x := by
    have := X.plain p.val
    apply X.K.inj p.val (X.inside hy) (X.inside a)
    rw [← s.eq (T y) hy,← s.eq x a,← e y b]
    exact f.property
  have k : IsPathConnected (X.disc p) :=
    (convex_ball _ _).isPathConnected ⟨0,X.zero p⟩
  exact ⟨X.linear p.val f.val m,moveChart f.val k T.continuous.continuousOn e,w,
    moveChart_app f k _ e b w⟩

end Manifold

end LeanK6.Divisibility.NormalAction
end

