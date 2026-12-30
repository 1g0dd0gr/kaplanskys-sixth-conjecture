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

public import LeanK6.Rigidity.SphereComparisons.Rigid
public import LeanK6.Rigidity.SphereComparisons.CoordinateDual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500

/-! # The reversed dual word in the chosen simple colors and the pairing on invariants -/

open Module
open scoped Matrix

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.PeriodMaps.InvariantIntegral

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
variable {k J I : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  (C D : I → Label k J)
  (f : ∀ i : I, (C i).X ≃ₗ[k] (D i).X)

def wordOf_pointwiseTransport :
    ∀ p : List I, (wordOf C p).X ≃ₗ[k] (wordOf D p).X
  | [] => LinearEquiv.refl k k
  | i :: p => TensorProduct.congr (f i) (wordOf_pointwiseTransport p)

theorem wordOf_pointwiseTransport_equiv
    (hf : ∀ i : I, LeanK6.PeriodMaps.InvariantIntegral.Equivariant (C i).act (D i).act (f i).toLinearMap)
    (p : List I) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (wordOf C p).act (wordOf D p).act
      (wordOf_pointwiseTransport C D f p).toLinearMap := by
  induction p with
  | nil =>
    intro g x
    rfl
  | cons i p ih =>
    change LeanK6.PeriodMaps.InvariantIntegral.Equivariant (pair (C i).act (wordOf C p).act)
      (pair (D i).act (wordOf D p).act)
      (TensorProduct.map (f i).toLinearMap
        (wordOf_pointwiseTransport C D f p).toLinearMap)
    exact pair_map (C i).act (D i).act (wordOf C p).act (wordOf D p).act
      _ _ (hf i) ih

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.TraceBounds.Diagonal
open LeanK6.PeriodMaps.InvariantIntegral
noncomputable section

universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d)
  (hs : Function.Involutive (antipode k (A := J)))
 
include hs in
/-- The usual matrix-block classification of the dual also works for a split
table with empty slots. Only the source slot has to be nonzero in the
matrix-unit argument. An empty slot has zero vector space and is self-dual. -/
theorem exists_simple_dual_equiv (i : Fin n) :
    ∃ (j : Fin n) (f : (Fin (d j) → k) ≃ₗ[k] (Fin (d i) → k)),
      LeanK6.PeriodMaps.InvariantIntegral.Equivariant (simple e j) (dualAct e i) f.toLinearMap := by
  by_cases h : d i = 0
  · refine ⟨i, LinearEquiv.refl _ _, ?_⟩
    intro g x
    funext j
    exact False.elim (Nat.not_lt_zero j.val (j.isLt.trans_eq h))
  letI : NeZero (d i) := ⟨h⟩
  obtain ⟨y,hy⟩ := exists_ne (0 : Fin (d i) → k)
  let b := dualAct e i
  have ht : ∃ j, ∃ l : Fin (d j), ∃ z, b (coord e j l z) y ≠ 0 := by
    by_contra! he
    apply hy
    calc
      y = b 1 y := by rw [map_one]; rfl
      _ = 0 := by rw [← coord_sum e]; simp only [map_sum,LinearMap.sum_apply,he,Finset.sum_const_zero]
  obtain ⟨j,l,z,hz⟩ := ht
  let f := (acts b y).comp (coord e j l)
  have hf : LeanK6.PeriodMaps.InvariantIntegral.Equivariant (simple e j) b f := by
    intro g x
    simp only [f,LinearMap.comp_apply,acts_apply,coord_equiv,map_mul,mul_apply_eq_comp]
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro x hx
    by_contra h
    obtain ⟨g,hg⟩ := transitive _ (simple_surj e j) h z
    apply hz
    change f z = 0
    rw [← hg,hf,hx,map_zero]
  have hu : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := transitive _ (dualAct_surj e hs i) (show f z ≠ 0 from hz) x
    exact ⟨simple e j g z,(hf g z).trans hg⟩
  exact ⟨j,LinearEquiv.ofBijective f ⟨hi,hu⟩,hf⟩


def dualIndex (i : Fin n) : Fin n := (exists_simple_dual_equiv e hs i).choose

def dualSimpleEquiv (i : Fin n) :
    (Fin (d (dualIndex e hs i)) → k) ≃ₗ[k] (Fin (d i) → k) :=
  (exists_simple_dual_equiv e hs i).choose_spec.choose

theorem dualSimpleEquiv_equiv (i : Fin n) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (simple e (dualIndex e hs i)) (dualAct e i)
      (dualSimpleEquiv e hs i).toLinearMap :=
  (exists_simple_dual_equiv e hs i).choose_spec.choose_spec

/-- For simple labels use the representatives chosen in `classify`. -/
theorem dualIndex_eq [∀ i, NeZero (d i)] (i : Fin n) :
    dualIndex e hs i = duality e hs i := rfl

theorem dualSimpleEquiv_eq [∀ i, NeZero (d i)] (i : Fin n) :
    dualSimpleEquiv e hs i = dualIso e hs i := rfl

def chosenPhysicalDualFamily (i : Fin n) : Label k J :=
  letter e (dualIndex e hs i)

theorem chosenPhysicalDualFamily_eq [∀ i, NeZero (d i)] (i : Fin n) :
    chosenPhysicalDualFamily e hs i = letter e (duality e hs i) := rfl

def dualColorEquiv (i : Fin n) :
    (dualSimpleLabel (letter e i)).X ≃ₗ[k] (chosenPhysicalDualFamily e hs i).X :=
  ((dualSimpleEquiv e hs i).trans ((Pi.basisFun k (Fin (d i))).dualBasis.equivFun.symm)).symm

theorem dualColorEquiv_equiv (i : Fin n) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (dualSimpleLabel (letter e i)).act
      (chosenPhysicalDualFamily e hs i).act
      (dualColorEquiv e hs i).toLinearMap := by
  exact equiv_symm _ _ _ (equivariant_trans _ _
    (dualSimpleEquiv_equiv e hs i) (sameChosenCoordinateDual_equiv e i))

def dualWordAmbientEquiv (p : List (Fin n)) :
    Dual k (word e p).X ≃ₗ[k] (wordOf (chosenPhysicalDualFamily e hs) p.reverse).X :=
  (reverseDualWordCarrier (letter e) p).trans
    (wordOf_pointwiseTransport (dualSimpleLabel ∘ letter e)
      (chosenPhysicalDualFamily e hs) (dualColorEquiv e hs) p.reverse)

theorem dualWordAmbientEquiv_equiv (p : List (Fin n)) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (dualAction k J (word e p).act)
      (wordOf (chosenPhysicalDualFamily e hs) p.reverse).act
      (dualWordAmbientEquiv e hs p).toLinearMap :=
  equivariant_trans _ _ (reverseDualWordCarrier_equiv (letter e) p)
    (wordOf_pointwiseTransport_equiv _ _ _
      (dualColorEquiv_equiv e hs) p.reverse)

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators
