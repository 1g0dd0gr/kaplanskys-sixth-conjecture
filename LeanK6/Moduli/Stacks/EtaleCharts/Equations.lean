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

public import LeanK6.Moduli.Stacks.EtaleCharts.Criteria

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

namespace Equations
open PolynomialData MvPolynomial

variable {X : Affine} {x : X.C} (q : Equations X x)

theorem vanish (y : X.C) (j : X.J) : value (X.eqn j) y.val = 0 :=
  y.property j

theorem system_zero (y : X.C) : q.system y.val = 0 :=
  funext fun _ => vanish y _

theorem locus {y : X.I → ℂ} (h : value q.den y ≠ 0) (k : q.system y = 0) :
    y ∈ X.locus ℂ := by
  intro j
  have t := congrArg (aeval (R:=ℂ) y) (q.factor j)
  rw [map_mul,map_sum] at t
  apply (mul_eq_zero.mp (t.trans ?_)).resolve_left h
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul,show aeval y (X.eqn (q.row i)) = 0 from congrFun k i,mul_zero]

theorem tangent {v : X.I → ℂ} : v ∈ X.tangent x ↔ q.jacobian v = 0 := by
  refine ⟨fun h => funext fun k => h (q.row k),fun h j => ?_⟩
  have eq := congrArg (fun p => jac p x.val v) (q.factor j)
  rw [jac_mul,vanish,zero_mul,add_zero,jac_sum] at eq
  apply (mul_eq_zero.mp (eq.trans ?_)).resolve_left q.nonzero
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [jac_mul,vanish,show jac (X.eqn (q.row i)) x.val v = 0 from congrFun h i,mul_zero,
    zero_mul,add_zero]

theorem smooth {d : ℕ∞ω} : ContDiff ℂ d q.system :=
  contDiff_pi.mpr fun k => PolynomialData.smooth (X.eqn (q.row k))

theorem derivative (v : X.I → ℂ) :
    fderiv ℂ q.system x.val v = q.jacobian v := by
  funext j
  have h := fderiv_apply ((q.smooth (d:=1)).differentiable one_ne_zero x.val) j
  exact (congrArg (fun L : (X.I → ℂ) →L[ℂ] ℂ => L v) h.symm).trans
    (PolynomialData.derivative (X.eqn (q.row j)) x.val v)

theorem dker {v : X.I → ℂ} :
    v ∈ X.tangent x ↔ fderiv ℂ q.system x.val v = 0 := by
  rw [q.tangent,q.derivative]

end Equations

namespace StandardSmooth
variable {X : Affine} {n : ℕ} {x : X.C} (s : StandardSmooth X n x)

theorem surjective : Function.Surjective (fderiv ℂ s.eqs.system x.val) := by
  intro y
  obtain ⟨v,hv⟩ := s.invertible.surjective (0,y)
  exact ⟨v,(s.eqs.derivative v).trans (congrArg Prod.snd hv)⟩

theorem projection : Set.BijOn (fun v : X.I → ℂ => v ∘ s.index) (X.tangent x) Set.univ := by
  refine ⟨fun _ _ => trivial,fun u hu v hv h => s.invertible.injective ?_,fun w _ => ?_⟩
  · exact Prod.ext h ((s.eqs.tangent.mp hu).trans (s.eqs.tangent.mp hv).symm)
  · obtain ⟨v,hv⟩ := s.invertible.surjective (w,0)
    exact ⟨v,s.eqs.tangent.mpr (congrArg Prod.snd hv),congrArg Prod.fst hv⟩

end StandardSmooth

end LeanK6.Divisibility.Algebraic
end
