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

public import LeanK6.Divisibility.TensorProducts.Mixed
public import LeanK6.Divisibility.TensorProducts.TensorHomCoordinates
public import LeanK6.TensorNorms.Filtrations.Letter

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # External products of pairs of Yang–Baxter generators. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct Kronecker
set_option maxHeartbeats 950000
variable {K ι κ B C D : Type*} [Field K] [Fintype ι] [Fintype κ]
  {t : Table ι} {u : Table κ} {x : Slot ι → K} {y : Slot κ → K}
  [Ring B] [Algebra K B] [Ring C] [Algebra K C] [Ring D] [Algebra K D]

theorem coupled (F : B →ₗ[K] C →ₗ[K] D) (f : ι → B) (g : κ → C) :
    F (∑ i, f i) (∑ j, g j) = ∑ i : ι × κ, F (f i.1) (g i.2) := by
  rw [Fintype.sum_prod_type,map_sum F,LinearMap.sum_apply]
  simp only [map_sum]

theorem coupled_scalar (F : B →ₗ[K] C →ₗ[K] D) (a b : K) (x : B) (y : C) :
    F (a • x) (b • y) = (a * b) • F x y := by
  rw [map_smul F,LinearMap.smul_apply,map_smul,smul_smul]

def merge (P : Pair t x B) (Q : Pair u y C)
    (F : B →ₗ[K] C →ₗ[K] D) (h1 : F 1 1 = 1)
    (hm : ∀ a b c d, F a b * F c d = F (a*c) (b*d)) :
    Pair (times t u) (grid x y) D where
  R i := F (P.R i.1) (Q.R i.2)
  A i := F (P.A i.1) (Q.A i.2)
  unit := by
    have h := congrArg₂ (fun a b => F a b) P.unit Q.unit
    simpa only [coupled,coupled_scalar,h1,times,Nat.cast_mul] using h
  mul i j := by
    rw [hm,P.mul,Q.mul,coupled]
    simp only [coupled_scalar,times,Nat.cast_mul]
  counital := by
    have h := congrArg₂ (fun a b => F a b) P.counital Q.counital
    simpa only [coupled,coupled_scalar,h1,counit,grid] using h
  co i j := by
    rw [hm,P.co,Q.co,coupled]
    simp only [coupled_scalar,comul,grid]
  mixed h r := by
    have e := congrArg₂ (fun a b => F a b) (P.mixed h.1 r.1) (Q.mixed h.2 r.2)
    simp only [coupled,coupled_scalar] at e
    simp only [hm,comul,grid,times,Nat.cast_mul]
    refine Eq.trans ?_ (e.trans ?_)
    all_goals
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun g _ => ?_
      congr 1
      exact mul_mul_mul_comm _ _ _ _

def together (P : Pair t x B) (Q : Pair u y C) :
    Pair (times t u) (grid x y) (B ⊗[K] C) :=
  merge P Q (TensorProduct.mk K B C) Algebra.TensorProduct.one_def.symm
    (fun _ _ _ _ => Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)

variable {H : Type*} [Ring H] [HopfAlgebra K H] [DecidableEq ι]
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

def sheet (U V : Letter.{0} t (read b)) :
    Pair (times t t) (grid (read b) (cop (read b))) (Matrix (U.V × V.V) (U.V × V.V) K) :=
  merge (Pair.asPair U.R U.A U.compatible)
    (oppositePair b hb hs (Pair.asPair V.R V.A V.compatible))
    (LinearMap.compr₂ (TensorProduct.mk K _ _) TensorHomCoordinates.coordEquiv.toLinearMap)
    (by change (1 : Matrix U.V U.V K) ⊗ₖ (1 : Matrix V.V V.V K) = _; rw [Matrix.one_kronecker_one])
    (fun a c d e => by change (a ⊗ₖ c) * (d ⊗ₖ e) = (a*d) ⊗ₖ (c*e); rw [Matrix.mul_kronecker_mul])

def box (U V : Letter.{0} t (read b)) :
    Letter.{0} (times t t) (grid (read b) (cop (read b))) where
  V := U.V × V.V
  R := (sheet b hb hs U V).onR (AlgHom.id K _)
  A := (sheet b hb hs U V).onA (AlgHom.id K _)
  compatible := (sheet b hb hs U V).compat (AlgHom.id K _)

end LeanK6.TraceBounds.External
