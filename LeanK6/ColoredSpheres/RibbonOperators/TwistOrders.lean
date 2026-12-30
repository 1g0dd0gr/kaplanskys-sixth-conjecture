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

public import LeanK6.ColoredSpheres.RibbonOperators.Absorb
public import LeanK6.ColoredSpheres.RibbonOperators.Split

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A uniform positive torsion exponent for the twist and all block monodromies -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

open LeanK6.GroundField
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
namespace Crossing
variable (T : Crossing k J)
local notation "S" => antipode k (A:=J)

theorem slot_torsion [Module.Finite k J] (i : Fin n) (hs : Function.Involutive S) :
    slot e i T.curl ^ (d i * (finrank k J * finrank k J)) = 1 := by
  obtain ⟨z,hz⟩ := central_scalar e i T.curl (T.curl_commute hs)
  have he := TwistOrders.det_curl (simple e i) T hs
  have hu : simple e i T.curl = z • 1 := by
    change Matrix.toLinAlgEquiv' (slot e i T.curl) = _
    rw [hz,map_smul,map_one]
  rw [hu,LinearMap.det_smul,map_one,mul_one,Module.finrank_pi,Fintype.card_fin,← pow_mul] at he
  rw [hz,smul_pow,he,one_pow,one_smul]

include e in
theorem uniform_torsion (hs : Function.Involutive S) :
    T.curl ^ ((∏ i, d i) * (finrank k J * finrank k J)) = 1 := by
  letI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  apply eq_of_slots e
  intro i
  rw [map_pow,map_one]
  have hd : d i * (finrank k J * finrank k J) ∣
      (∏ j, d j) * (finrank k J * finrank k J) :=
    mul_dvd_mul (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (dvd_refl _)
  obtain ⟨m,hm⟩ := hd
  rw [hm,pow_mul,T.slot_torsion e i hs,one_pow]

include e in
theorem twist_exponent [∀ i, NeZero (d i)] (hs : Function.Involutive S) :
    ∃ m : ℕ, 0 < m ∧ T.curl ^ m = 1 := by
  letI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  letI : Nontrivial J := Bialgebra.nontrivial (R:=k)
  have hJ : 0 < finrank k J := Module.finrank_pos
  refine ⟨_,?_,T.uniform_torsion e hs⟩
  exact Nat.mul_pos (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (d i))))
    (Nat.mul_pos hJ hJ)

include e in
theorem uniform_monodromy [∀ i, NeZero (d i)] (hs : Function.Involutive S) :
    ∃ m : ℕ, 0 < m ∧ T.curl ^ m = 1 ∧
      ∀ {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
        (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y), (T.fullTurn a b)^m = 1 := by
  obtain ⟨m,hm,h⟩ := T.twist_exponent e hs
  exact ⟨m,hm,h,fun {_ _} _ _ _ _ a b => T.fullTurn_pow a b hs h⟩

end Crossing

end LeanK6.ColoredSpheres.Braid

