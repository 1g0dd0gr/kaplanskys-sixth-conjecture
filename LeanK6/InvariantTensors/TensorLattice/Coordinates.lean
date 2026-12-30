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

public import LeanK6.InvariantTensors.TensorLattice.Mixed

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.TensorLattice
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField Module
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I J k : Type*} [Field k] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {d : I → ℕ}

abbrev Standard (k : Type*) [Field k] {I : Type*} (d : I → ℕ) :=
  ∀ i, Basis (Fin (d i)) k (Fin (d i) → k)

def record (b c : SetOfBases k d V) : Standard k d :=
  fun i => (c i).map (b i).equivFun

def restore (b : SetOfBases k d V) (B : Standard k d) : SetOfBases k d V :=
  fun i => (B i).map (b i).equivFun.symm

theorem record_restore (b : SetOfBases k d V) (B : Standard k d) :
    record b (restore b B) = B := by
  funext i
  ext a : 1
  rw [record,restore,Basis.map_apply,Basis.map_apply,LinearEquiv.apply_symm_apply]

theorem record_repr (b c : SetOfBases k d V) (i : I) (a u : Fin (d i)) :
    (record b c i).repr (Pi.single a 1) u = (c i).repr (b i a) u := by
  rw [record,Basis.map_repr,LinearEquiv.trans_apply,Basis.equivFun_symm_single]

theorem record_entry (b c : SetOfBases k d V) (i : I) (a u : Fin (d i)) :
    record b c i a u = (b i).dualBasis u (c i a) := by
  rw [record,Basis.map_apply,Basis.equivFun_apply,Basis.dualBasis_apply]

theorem change_coordinates (b c : SetOfBases k d V) (s t : J → List I)
    (x : ∀ j, Mixed k V (s j) (t j)) (y : Coefficient d s t) :
    coordinates c s t x y = inBasis d s t (coordinates b s t x) (record b c) y := by
  rcases y with ⟨j,a,l⟩
  unfold coordinates inBasis
  let B := basis b (s j) (t j)
  calc
    _ = (basis c (s j) (t j)).coord (a,l) (∑ w, B.repr (x j) w • B w) := by rw [B.sum_repr]; rfl
    _ = _ := by
      rw [map_sum,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [B,map_smul,Basis.coord_apply,smul_eq_mul,basis_apply,repr_simple,
        record_repr,record_entry]
      ac_rfl

end LeanK6.Divisibility.TensorLattice
end
