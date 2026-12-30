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

public import LeanK6.Algebra.Double.ActualBlocks
public import LeanK6.Algebra.Double.Faithful

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Lifting objects and detecting morphisms in a single split basis

Every object with compatible action and coaction lifts to a representation in these coordinates.
For a rectangular matrix to be an intertwiner it suffices and is
necessary that it intertwine the two restricted generator families.
-/

noncomputable section
namespace LeanK6.Power.Half.Double.Block
open Module LeanK6.GroundField
variable {K ι J B : Type*} [Field K] [Fintype ι] [Fintype J] [Ring B] [Algebra K B]
  {t : Table ι} {x : Slot ι → K} {T : Table J}
  {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def actionHom (u : Basis J K B) (hu : Fits u T) (R : Action T K V) :
    B →ₐ[K] Matrix V V K :=
  AlgHom.ofLinearMap (R.eval.comp (row u))
    (by rw [LinearMap.comp_apply,row_unit u hu,R.eval_unit])
    (by intro a b; simp only [LinearMap.comp_apply,R.eval_mul,row_prod u hu])

theorem basis_entry (u : Basis J K B) (hu : Fits u T) (R : Action T K V) (i : J) :
    actionHom u hu R (u i) = R.mat i := by
  classical
  change ∑ j, row u (u i) j • R.mat j = _
  simp [row_app,Basis.coord_apply,Finsupp.single_apply,ite_smul]

theorem on_generators (u : Basis J K B) (hu : Fits u T)
    (P : Pair t x B) (hP : Leg.Generates K P.R P.A)
    (R : Action T K V) (S : Action T K W) (f : Matrix W V K) :
    (∀ j, f * R.mat j = S.mat j * f) ↔
      (∀ i, f * ((gens u hu P).action R).mat i = ((gens u hu P).action S).mat i * f) ∧
      (∀ i, f * ((gens u hu P).coaction R).mat i = ((gens u hu P).coaction S).mat i * f) := by
  let φ := actionHom u hu R
  let ψ := actionHom u hu S
  constructor
  · intro hf
    have h (g : J → K) : f * R.eval g = S.eval g * f := by
      simp only [Action.eval,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_sum,Matrix.mul_smul,
        Matrix.sum_mul,Matrix.smul_mul,hf]
    exact ⟨fun _ => h _,fun _ => h _⟩
  · rintro ⟨r,a⟩ j
    have h : ∀ z : B, f * φ z = ψ z * f := by
      refine hP.induct (m := fun z => f * φ z = ψ z * f) ?_ r a ?_ ?_
      · intro k
        simp only [map_smul,map_one,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
          Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
      · intro g d hg hd
        rw [map_mul,map_mul,← Matrix.mul_assoc,hg,Matrix.mul_assoc,hd,Matrix.mul_assoc]
      · intro g d hg hd
        rw [map_add,map_add,Matrix.mul_add,Matrix.add_mul,hg,hd]
    rw [← basis_entry u hu R j,← basis_entry u hu S j]
    exact h _

theorem lift (u : Basis J K (Presented t x)) (hu : Fits u T)
    (R : Action t K V) (A : Coaction x V) (h : CompatibleActionCoaction R A) :
    ∃ Q : Action T K V,
      ((gens u hu (universal t x)).action Q).mat = R.mat ∧
      ((gens u hu (universal t x)).coaction Q).mat = A.mat := by
  let P := Pair.asPair R A h
  refine ⟨rep u hu P.lift,?_,?_⟩
  · funext i
    exact (eval u hu P.lift (genR t x i)).trans (P.liftR i)
  · funext i
    exact (eval u hu P.lift (genA t x i)).trans (P.liftA i)

variable {H : Type*} [Ring H] [HopfAlgebra K H] [DecidableEq ι]
theorem detects (b : Basis ι K H) (hb : Fits b t) (u : Basis J K (Presented t (read b)))
    (hu : Fits u T) (i : ι) :
    (gens u hu (universal t (read b))).act i ≠ 0 := by
  let Y := Faithful.letter b hb
  obtain ⟨Q,hQ,_⟩ := lift u hu Y.R Y.A Y.compatible
  intro e
  apply Faithful.letter_ne_zero b hb i
  have hz := congrFun hQ i
  change Q.eval ((gens u hu (universal t (read b))).act i) = Y.R.mat i at hz
  rw [e,map_zero] at hz
  exact hz.symm

end LeanK6.Power.Half.Double.Block
