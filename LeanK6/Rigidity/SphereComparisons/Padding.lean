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

public import LeanK6.ColoredSpheres.RelativeHomology.Adjoin
public import LeanK6.ColoredSpheres.RibbonOperators.Partner
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §4.6, last paragraph.  Inserting the prescribed auxiliary pairs gives
a section as well as a quotient, and both maps commute with the braid,
which is extended by the identity on the new disk. -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.Padding
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.TraceBounds.AntipodeTrace LeanK6.GroundField InvariantIntegral FourFaces
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4400
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} (C : I → Label k J) (T : Crossing k J) (p q : List I)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

def insert_cup (y:invSpace (A q)) : invSpace (A p) →ₗ[k] invSpace (A (p++q)) where
  toFun x := cup C p q x y
  map_add' x z := by
    apply Subtype.ext
    simp only [cup_val,Submodule.coe_add,TensorProduct.add_tmul,map_add]
  map_smul' c x := by
    apply Subtype.ext
    simp only [cup_val,Submodule.coe_smul,←TensorProduct.smul_tmul',map_smul,RingHom.id_apply]

theorem insert_action (y:invSpace (A q)) (g:loopsOf C T p) (x:invSpace (A p)) :
    fixedOf C T (p++q) (prolong C T p q g) (insert_cup C p q y x) =
      insert_cup C p q y (fixedOf C T p g x) := by
  apply Subtype.ext
  exact mapJoin_tmul C g.val (LinearEquiv.refl k (U q)) x.val y.val

variable [Fintype I] [DecidableEq I]

/-- Extend the braid by the identity on the interval of added pairs. -/
def padBraid (g : DiskBraids.colored p) : DiskBraids.colored (p ++ q) :=
  let h : p.length ≤ (p ++ q).length := by simp
  ⟨DiskBraids.pad h g.val, ((liftLoop_track C T g).suffix q h rfl rfl).labels⟩

theorem padBraid_loop (g : DiskBraids.colored p) :
    artinLoopsOf C T (p ++ q) (padBraid C T p q g) =
      prolong C T p q (artinLoopsOf C T p g) := by
  apply Subtype.ext
  exact (liftLoop_track C T (padBraid C T p q g)).unique
    ((liftLoop_track C T g).suffix q (by simp) rfl rfl)

/-- The section and the retraction commute with the padded operator.
The braid on the right fixes the added disk pointwise. -/
theorem direct_summand (E : Integral k J) (partners : ∀ i : I, ∃ j, HasCup C [i,j])
    (m : ℕ) :
    ∃ q : List I, (∀ i, m ≤ tally (p ++ q) i) ∧
    ∃ (a : invSpace (A p) →ₗ[k] invSpace (A (p ++ q)))
      (b : invSpace (A (p ++ q)) →ₗ[k] invSpace (A p)),
      Function.LeftInverse b a ∧ ∀ g : DiskBraids.colored p,
        (∀ x, artinOf C T (p ++ q) (padBraid C T p q g) (a x) = a (artinOf C T p g x)) ∧
        (∀ y, b (artinOf C T (p ++ q) (padBraid C T p q g) y) = artinOf C T p g (b y)) := by
  obtain ⟨q, ⟨y, hy⟩, hm⟩ := cup_abundant C partners m Finset.univ
  obtain ⟨f, hf⟩ := dual_vector (k := k) (show y.val ≠ 0 from fun h => hy (Subtype.ext h))
  refine ⟨q, fun i => ?_, insert_cup C p q y, retract C p q E f, retract_cup C p q E f y hf, ?_⟩
  · rw [tally_append]
    exact (hm i (Finset.mem_univ _)).trans (Nat.le_add_left _ _)
  intro g
  simp only [artinOf, MonoidHom.comp_apply, padBraid_loop]
  exact ⟨insert_action C T p q y (artinLoopsOf C T p g),
    retract_action C T p q E f (artinLoopsOf C T p g)⟩

end LeanK6.PeriodMaps.Padding
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Common
open Module LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.TraceBounds.AntipodeTrace LeanK6.GroundField FourFaces
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4200

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A := J)))
  (H : Integral k J)

def UnitEigen {X : Type*} [AddCommGroup X] [Module k X] (u : End k X) : Prop :=
  ∀ z : k, Module.End.HasEigenvalue u z → z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹

theorem lattice_eigen {X : Type*} [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] {u : End k X} (lattice : StableLattice u) :
    UnitEigen u := by
  intro z hz
  apply lattice.matrix_units (finBasis k X)
  rwa [LinearMap.charpoly_toMatrix, ← End.hasEigenvalue_iff_isRoot_charpoly]

include hs H in
theorem braid_units_of_high_multiplicity (m : ℕ)
    (high : ∀ w : List (Fin n), (∀ i, m ≤ tally w i) →
      ∀ u : DiskBraids.colored w, UnitEigen (artinAction e T w u))
    (p : List (Fin n)) (g : DiskBraids.colored p) :
    UnitEigen (artinAction e T p g) := by
  intro z hz
  obtain ⟨q, hq, a, b, inv, commute⟩ :=
    Padding.direct_summand (letter e) T p H (partner e hs) m
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  apply high _ hq (Padding.padBraid (letter e) T p q g)
  refine End.hasEigenvalue_of_hasEigenvector (x := a x) ?_
  refine ⟨End.mem_eigenspace_iff.mpr ?_, fun e => hx.2 (inv.injective (e.trans (map_zero a).symm))⟩
  rw [(commute g).1, hx.apply_eq_smul, map_smul]

theorem trace_of_units {X : Type*} [AddCommGroup X] [Module k X]
    [IsAlgClosed k] [FiniteDimensional k X] {u : End k X} (h : UnitEigen u) :
    IsIntegral ℤ (LinearMap.trace k X u) := by
  rw [LinearMap.trace_eq_matrix_trace k (finBasis k X), Matrix.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro y hy
  have v := Polynomial.isRoot_of_mem_roots hy
  rw [LinearMap.charpoly_toMatrix] at v
  exact (h y ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr v)).2.1

end LeanK6.PeriodMaps.Sphere.LocalSystems.Common
end
