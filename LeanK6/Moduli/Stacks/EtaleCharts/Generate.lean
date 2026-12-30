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

public import LeanK6.Moduli.Stacks.EtaleCharts.Conormal
public import LeanK6.Moduli.Stacks.EtaleCharts.TangentRankBase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.IndependentRows
open MvPolynomial Conormal

variable {X : Affine} {x : X.C} {n : ℕ} (r : IndependentRows X x n)

def selected (k : r.K) := X.eqn (r.row k)

abbrev equations := Ideal.span (Set.range r.selected)

def combine (j : X.J) := ∑ k, MvPolynomial.C (r.coeff j k) * r.selected k

theorem combine_mem (j : X.J) : r.combine j ∈ r.equations :=
  Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k))

theorem combine_diff (j : X.J) (i : X.I) :
    aeval x.val (pderiv i (X.eqn j - r.combine j)) = 0 := by
  rw [map_sub,map_sub,sub_eq_zero,r.span j i]
  simp only [combine,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,aeval_C,selected]
  rfl

theorem span_mod (h : Algebra.FormallySmooth ℂ X.Coord) :
    X.relations ≤ r.equations ⊔ product x := by
  have k : r.equations ≤ X.relations := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span (Set.mem_range_self (r.row i))
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have p : X.eqn j ∈ X.relations := Ideal.subset_span (Set.mem_range_self j)
  have e := zero_of_zero_derivative x h
    (X.relations.sub_mem p (k (r.combine_mem j))) (r.combine_diff j)
  exact Submodule.mem_sup.mpr ⟨_,r.combine_mem j,_,e,add_sub_cancel _ _⟩

theorem generate (h : Algebra.FormallySmooth ℂ X.Coord) :
    ∃ d : MvPolynomial X.I ℂ, aeval x.val d = 1 ∧
      ∀ j, ∃ c : r.K → MvPolynomial X.I ℂ, d * X.eqn j = ∑ k, c k * r.selected k := by
  have finite : X.relations.FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨d,hd,hg⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := maximal x) (N := r.equations) finite le_rfl (r.span_mod h)
  have eq : aeval x.val (d-1) = 0 := hd
  rw [map_sub,map_one,sub_eq_zero] at eq
  refine ⟨d,eq,fun j => ?_⟩
  have p : X.eqn j ∈ X.relations := Ideal.subset_span (Set.mem_range_self j)
  have e : d * X.eqn j ∈ r.equations := hg (Submodule.smul_mem_pointwise_smul _ d _ p)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp e
  exact ⟨c,hc.symm⟩

def standard (h : Algebra.FormallySmooth ℂ X.Coord) : StandardSmooth X n x :=
  let d := (r.generate h).choose
  let g := (r.generate h).choose_spec
  ⟨⟨r.K,r.row,d,g.1.trans_ne one_ne_zero,fun j => (g.2 j).choose,
    fun j => (g.2 j).choose_spec⟩,r.index,r.invertible⟩

end LeanK6.Divisibility.Algebraic.IndependentRows
end
