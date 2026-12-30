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

public import LeanK6.Moduli.Stacks.EtaleCharts.TangentRankBase
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

namespace TangentDim

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]

theorem select (r : I → V →ₗ[ℂ] ℂ) :
    ∃ (K : Type) (_ : Fintype K) (row : K → I) (c : I → K → ℂ),
      LinearIndependent ℂ (r ∘ row) ∧ ∀ i, r i = ∑ k, c i k • r (row k) := by
  obtain ⟨K,row,inj,span,ind⟩ := exists_linearIndependent' ℂ r
  let _ := Fintype.ofInjective row inj
  have e (i : I) : ∃ c : K → ℂ, ∑ k, c k • r (row k) = r i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ (v:=r ∘ row)).mp
    rw [span]
    exact Submodule.subset_span (mem_range_self i)
  choose c hc using e
  exact ⟨K,inferInstance,row,c,ind,fun i => (hc i).symm⟩

theorem surjective {r : I → V →ₗ[ℂ] ℂ} (hr : LinearIndependent ℂ r) :
    Function.Surjective (LinearMap.pi r) := by
  intro c
  have s : Function.Surjective (Finsupp.linearCombination ℂ r).flip :=
    LinearMap.flip_surjective_iff₁.mpr hr
  obtain ⟨x,hx⟩ := s (Finsupp.linearCombination ℂ c)
  refine ⟨x,?_⟩
  funext i
  have e := LinearMap.congr_fun hx (Finsupp.single i 1)
  rw [LinearMap.flip_apply,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
    one_smul,one_smul] at e
  exact e

theorem coordinates (r : I → V →ₗ[ℂ] ℂ)
    (sep : ∀ x y : V, (∀ i, r i x = r i y) → x = y)
    {n : ℕ} (hn : Module.finrank ℂ V = n) :
    ∃ index : Fin n → I, Function.Bijective (LinearMap.pi (r ∘ index)) := by
  obtain ⟨K,_,row,c,ind,span⟩ := select r
  have inj : Function.Injective (LinearMap.pi (r ∘ row)) := by
    intro x y h
    apply sep
    intro i
    rw [span i]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (c i k • ·) (show r (row k) x = r (row k) y from congrFun h k)
  have e := LinearEquiv.ofBijective (LinearMap.pi (r ∘ row)) ⟨inj,surjective ind⟩
  have hcard : Fintype.card K = n := by rw [← Module.finrank_pi ℂ,← e.finrank_eq,hn]
  let t := Fintype.equivFinOfCardEq hcard
  refine ⟨row ∘ t.symm,?_,surjective (ind.comp t.symm t.symm.injective)⟩
  intro x y h
  apply inj
  funext k
  have a : r (row (t.symm (t k))) x = r (row (t.symm (t k))) y := congrFun h (t k)
  rw [t.symm_apply_apply] at a
  exact a

end TangentDim
end LeanK6.Divisibility.Algebraic
end
