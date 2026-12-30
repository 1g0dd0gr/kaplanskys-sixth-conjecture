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

public import LeanK6.Moduli.Stacks.ChartMaps.Product

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ChartMaps
open CategoryTheory LeanK6.Divisibility.Orbifold LeanK6.PeriodMaps
open Set Filter Topology
open scoped Classical unitInterval CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B R : Orbifold.Atlas}


open Uniformization
open scoped ContDiff RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000

namespace LocalMap
variable (D : Normal A) (T : Normal R) (K : Normal B)
    (F : LocalMap (product A R) B)

def slices : R.Orb ⥤ A.Orb ⥤ B.Orb :=
  letI := locally D
  letI := locally T
  Normal.Slices.family (coordinate A R) F.induced

def Slice (d : R.Orb) : Prop :=
  Holomorphic D K F ((coordinate A R).left (R.point d))

theorem analytic {d : R.Orb} (h : Slice D K F d) :
    D.Analytic K ((slices D T F).obj d) := by
  let := locally D
  let := locally T
  exact Holomorphic.analytic h

variable (E : LocalSystem B.Orb) (ss : E.Semisimple) (a : E.H)
    {d d' : R.Orb} (γ : d ⟶ d') (f : Slice D K F d) (g : Slice D K F d')

def transport : (E.pull ((slices D T F).obj d)).Flat (E.pull ((slices D T F).obj d')) :=
  E.forward ((slices D T F).map γ)

theorem flat_iso :
    let P := transport D T F E γ
    let Q := E.backward ((slices D T F).map γ)
    (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v) :=
  ⟨E.backward_forward _,E.forward_backward _⟩

theorem lemma_4_1 :
    ((analytic D T K F g).restriction E ss a) =
      D.coefficientMap (transport D T F E γ) ((analytic D T K F f).restriction E ss a) :=
  Normal.Slices.equation_4_1 D K (slices D T F) E ss a γ (analytic D T K F f) (analytic D T K F g)

def leg {d : R.Orb} {x : A.Orb}
    (u : Germ D K F ((coordinate A R).left (R.point d)) x) :
    ((slices D T F).obj d).obj x ⟶ u.y :=
  letI := locally D
  letI := locally T
  u.initial

include f g in
theorem evaluate (x : A.Orb)
    (u : Germ D K F ((coordinate A R).left (R.point d)) x)
    (w : Germ D K F ((coordinate A R).left (R.point d')) x) (v : D.E) :
    E.T (leg D T K F w) (K.omega E ss a w.y (fderiv ℂ w.φ 0 v)) =
      E.parallel (((slices D T F).map γ).app x)
        (E.T (leg D T K F u) (K.omega E ss a u.y (fderiv ℂ u.φ 0 v))) := by
  let := locally D
  let := locally T
  exact Normal.Slices.formula D K (slices D T F) E ss a γ
    (analytic D T K F f) (analytic D T K F g) x u.branch w.branch v

end LocalMap

end LeanK6.Divisibility.ChartMaps
end

