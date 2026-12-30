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

public import LeanK6.Rigidity.HarmonicForms.Parallel
public import LeanK6.Rigidity.HarmonicForms.Decompose

@[expose] public section

set_option autoImplicit false

/-! §4.1. Complex representations and harmonic metrics. An irreducible
representation has a harmonic metric, and a representation with a harmonic
metric is semisimple. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

open Form

section Complex
variable {Γ : Type} [Group Γ] {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [FiniteDimensional ℂ D]

instance realFinite : FiniteDimensional ℝ D := FiniteDimensional.complexToReal D

/-- The operators of a complex representation as real operators. -/
def reals (ρ : Γ →* Module.End ℂ D) : Γ →* (D →L[ℝ] D) where
  toFun g := LinearMap.toContinuousLinearMap ((ρ g).restrictScalars ℝ)
  map_one' := ContinuousLinearMap.ext fun x => by
    change ρ 1 x = x
    rw [map_one]; rfl
  map_mul' g h := ContinuousLinearMap.ext fun x => by
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul]; rfl

theorem reals_apply (ρ : Γ →* Module.End ℂ D) (g : Γ) (x : D) : reals ρ g x = ρ g x := rfl

theorem turn_skew (v w : D) : ⟪turn D v,w⟫ = -⟪v,turn D w⟫ := by
  rw [← turn_inner,turn_turn,inner_neg_left]

/-- The adjoint of a map which commutes with the imaginary unit. -/
theorem adjoint_turn {D' : Type} [NormedAddCommGroup D'] [InnerProductSpace ℂ D']
    [FiniteDimensional ℂ D'] {A : D →L[ℝ] D'} (h : ∀ v, A (turn D v) = turn D' (A v)) (v : D') :
    ContinuousLinearMap.adjoint A (turn D' v) = turn D (ContinuousLinearMap.adjoint A v) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,turn_skew,turn_skew,
    ContinuousLinearMap.adjoint_inner_left,h]

/-- A complex representation with its dual. -/
def cpx (ρ : Γ →* Module.End ℂ D) : Pair Γ (turnL D) where
  ρ := reals ρ
  ρ' := {
    toFun := fun g => ContinuousLinearMap.adjoint (reals ρ g⁻¹)
    map_one' := by
      rw [inv_one,map_one]; exact ContinuousLinearMap.adjoint_id
    map_mul' := fun g h => by
      rw [mul_inv_rev,map_mul]; exact ContinuousLinearMap.adjoint_comp _ _ }
  lin g v := map_smul (ρ g) Complex.I v
  lin' g v := adjoint_turn (fun v => map_smul (ρ g⁻¹) Complex.I v) v
  dual g v w := by
    change ⟪reals ρ g v,ContinuousLinearMap.adjoint (reals ρ g⁻¹) w⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_right,Net.rep_inv (ρ := reals ρ)]

theorem cpx_apply (ρ : Γ →* Module.End ℂ D) (g : Γ) (x : D) : (cpx ρ).ρ g x = ρ g x := rfl

theorem cpx_irred {ρ : Γ →* Module.End ℂ D} (h : Simple ρ) : (cpx ρ).Irred := by
  intro S hS hJ
  let W : Submodule ℂ D := {
    carrier := S
    add_mem' := fun ha hb => S.add_mem ha hb
    zero_mem' := S.zero_mem
    smul_mem' := fun c x hx => by
      have e : c • x = c.re • x+c.im • turnL D x := by
        change _ = c.re • x+c.im • Complex.I • x
        rw [← Complex.coe_smul c.re,← Complex.coe_smul c.im,smul_smul,← add_smul,Complex.re_add_im]
      rw [e]
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ (hJ x hx)) }
  rcases h W (fun g x hx => hS g x hx) with b | t
  · left
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ W := hx
    rw [b] at this
    exact this
  · right
    rw [eq_top_iff]
    intro x _
    have : x ∈ W := by rw [t]; exact Submodule.mem_top
    exact this
end Complex

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)
  {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]

/-- A harmonic metric for an irreducible complex representation. -/
theorem exists_flat [Nonempty X] [Nontrivial D] {ρ : Γ →* Module.End ℂ D} (h : Simple ρ) :
    ∃ M : K.Metric (cpx ρ), M.Flat :=
  exists_metric (cpx_irred h) fun v w => turn_inner v w

variable {K}

/-- A representation with a harmonic metric is semisimple. -/
theorem reductive [Nonempty X] {ρ : Γ →* Module.End ℂ D} {M : K.Metric (cpx ρ)} (hM : M.Flat) :
    Semisimple ρ := by
  refine semisimple_of_simple fun W hW nW sW => ?_
  have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).mpr nW
  obtain ⟨M₀,h₀⟩ := K.exists_flat sW
  let T : W →L[ℝ] D := LinearMap.toContinuousLinearMap (W.subtype.restrictScalars ℝ)
  have Tv : ∀ v, T v = v.1 := fun v => rfl
  have hT : ∀ g v, T ((cpx (onSub ρ W hW)).ρ g v) = (cpx ρ).ρ g (T v) := fun g v => rfl
  have TJ : ∀ v, T (turn W v) = turn D (T v) := fun v => rfl
  obtain ⟨p⟩ := ‹Nonempty X›
  set S := adj M₀ M T p with hS
  have move : ∀ g v, S (ρ g v) = onSub ρ W hW g (S v) := fun g v => by
    have := adj_move M₀ M hT g p v
    rw [adj_constant M₀ M hT h₀ hM (g • p) p] at this
    exact this
  have SJ : ∀ v, S (turn D v) = turn W (S v) := fun v => by
    change op (inv (M₀.H p)) (ContinuousLinearMap.adjoint T (op (M.H p) (turnL D v))) =
      turnL W (op (inv (M₀.H p)) (ContinuousLinearMap.adjoint T (op (M.H p) v)))
    rw [comm (M.H p)]
    change op (inv (M₀.H p)) (ContinuousLinearMap.adjoint T (turn D (op (M.H p) v))) = _
    rw [adjoint_turn TJ]
    exact comm (inv (M₀.H p)) _
  have inj : ∀ v, S (T v) = 0 → v = 0 := fun v hv => by
    have := adj_inner M₀ M T p (T v) v
    rw [← hS,hv,map_zero,inner_zero_left] at this
    by_contra nz
    have nz' : T v ≠ 0 := fun z => nz (Subtype.ext z)
    exact (M.pos p _ nz').ne this
  let L : W →ₗ[ℝ] W := (S.comp T).toLinearMap
  have onto : Function.Surjective L := LinearMap.surjective_of_injective
    ((injective_iff_map_eq_zero L).mpr inj)
  refine ⟨{ carrier := {v | S v = 0}
            add_mem' := fun ha hb => by
              change S (_+_) = 0
              rw [map_add,ha,hb,add_zero]
            zero_mem' := map_zero S
            smul_mem' := fun c x hx => by
              have e : c • x = c.re • x+c.im • turn D x := by
                change _ = c.re • x+c.im • Complex.I • x
                rw [← Complex.coe_smul c.re,← Complex.coe_smul c.im,smul_smul,← add_smul,
                  Complex.re_add_im]
              change S (c • x) = 0
              change S x = 0 at hx
              rw [e,map_add,map_smul,map_smul,SJ,hx,map_zero,smul_zero,smul_zero,add_zero] },
    ⟨?_,?_⟩,fun g x hx => ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    exact congrArg Subtype.val (inj ⟨x,hx⟩ hx')
  · rw [codisjoint_iff,eq_top_iff]
    intro v _
    obtain ⟨w,hw⟩ := onto (S v)
    refine Submodule.mem_sup.mpr ⟨w.1,w.2,v-w.1,?_,add_sub_cancel _ _⟩
    change S (v-T w) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hw.symm
  · change S (ρ g x) = 0
    have hx' : S x = 0 := hx
    rw [move,hx',map_zero]
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
