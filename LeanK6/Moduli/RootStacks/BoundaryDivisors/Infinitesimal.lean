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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Equation
public import LeanK6.Moduli.Stacks.EtaleCharts.FormalDual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

open Moduli Moduli.Tree

namespace Slice
variable {m r : ℕ} {T : Tree m} (V : T.Node)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

omit [Algebra ℂ R] in
theorem update_power (x : Slice T r R) (z : R) (hz : z ^ r = x.root V ^ r) :
    (fun i => Function.update x.root V z i ^ r) = (fun i => x.root i ^ r) := by
  funext i
  by_cases h : i = V
  · subst i; rw [Function.update_self,hz]
  · rw [Function.update_of_ne h]

def replaceRoot (x : Slice T r R) (z : R) (hz : z ^ r = x.root V ^ r) : Slice T r R where
  shape := x.shape
  root := Function.update x.root V z
  admissible := by
    rw [update_power V x z hz]
    exact x.admissible

omit [Algebra ℂ R] in
theorem replace_base (x : Slice T r R) (z : R) (hz : z ^ r = x.root V ^ r) :
    (replaceRoot V x z hz).base = x.base := by
  exact Coarse.ext rfl (update_power V x z hz)

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem replace_push (x : Slice T r R) (z : R) (hz : z ^ r = x.root V ^ r)
    (f : R →+* S) (e : f z = f (x.root V)) :
    (replaceRoot V x z hz).push f = x.push f := by
  refine ext rfl (funext fun i => ?_)
  change f (Function.update x.root V z i) = f (x.root i)
  by_cases h : i = V
  · subst i; rw [Function.update_self,e]
  · rw [Function.update_of_ne h]

open scoped DualNumber

theorem infinitesimal [NeZero r] (hr : 2 ≤ r) (x : Slice T r ℂ) (h : x.root V = 0) :
    ∃ y : Slice T r (DualNumber ℂ), y.push Formal.π.toRingHom = x ∧
      y.base = x.base.push (algebraMap ℂ (DualNumber ℂ)) ∧ y.root V = ε ∧
      Contains (ordinary T r (Tree.cut V)) y ∧
      ¬ Contains (ordinary T r (Tree.cut V)).radical y := by
  let f := algebraMap ℂ (DualNumber ℂ)
  let q := x.push f
  have hq : q.root V = 0 := (congrArg f h).trans (map_zero f)
  have he : (ε : DualNumber ℂ) ^ r = q.root V ^ r := by
    rw [hq,zero_pow (NeZero.ne r)]
    exact pow_eq_zero_of_le hr (by rw [pow_two,DualNumber.eps_mul_eps])
  let y := replaceRoot V q ε he
  have ey : y.root V = ε := Function.update_self _ _ _
  refine ⟨y,?_,?_,ey,?_,?_⟩
  · exact replace_push V q _ he Formal.π.toRingHom (by rw [hq,map_zero]; rfl)
  · exact (replace_base V q _ he).trans
      (Coarse.ext rfl (funext fun i => (map_pow f (x.root i) r).symm))
  · rw [coarse_iff,replace_base,Coarse.section_node]
    exact (congrArg (· ^ r) hq).trans (zero_pow (NeZero.ne r))
  · rw [reduced_iff]
    change y.sectionVal (.inr (Tree.cut V)) ≠ 0
    rw [section_node,ey]
    exact fun e => one_ne_zero (α:=ℂ) (congrArg TrivSqZeroExt.snd e)

end Slice

end LeanK6.Divisibility.RootAlgebra
end
