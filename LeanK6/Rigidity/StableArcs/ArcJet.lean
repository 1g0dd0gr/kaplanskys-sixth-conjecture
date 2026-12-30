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

public import LeanK6.Rigidity.StableArcs.ArcSection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]


open TrivSqZeroExt

structure Fractional (R : Type) [CommRing R] where
  n : R
  d : R
  a : R
  b : R
  etale : IsUnit (a * d - n * b)

namespace Fractional
variable (L : Fractional R) {q x t v : R}

def Maps (x q : R) : Prop := q * (L.d + x * L.b) = L.n + x * L.a

def Jets (q v t : R) : Prop :=
  (inl q + inr t : DualNumber R) * (inl L.d + inr (v * L.b)) = inl L.n + inr (v * L.a)

def inverse (q : R) : R := (q * L.d - L.n) * Ratios.Data.invUnit (L.a - q * L.b)

def retract (q t : R) : R := t * L.d * Ratios.Data.invUnit (L.a - q * L.b)

theorem pivot (h : L.Maps x q) : IsUnit (L.a - q * L.b) := by
  have e : (L.a - q * L.b) * (L.d + x * L.b) = L.a * L.d - L.n * L.b := by
    unfold Maps at h
    linear_combination -L.b * h
  exact isUnit_of_mul_isUnit_left (e.symm ▸ L.etale)

theorem inverse_eq (h : L.Maps x q) : L.inverse q = x := by
  have u := L.pivot h
  have e : q * L.d - L.n = x * (L.a - q * L.b) := by
    unfold Maps at h
    linear_combination h
  rw [inverse,e,Ratios.Data.invUnit,dite_eq_left u,mul_assoc,u.mul_val_inv,mul_one]

theorem jets_iff : L.Jets q v t ↔ L.Maps 0 q ∧ t * L.d = v * (L.a - q * L.b) := by
  simp only [Jets,TrivSqZeroExt.ext_iff,Maps,fst_add,snd_add,fst_mul,
    DualNumber.snd_mul,fst_inl,snd_inl,fst_inr,snd_inr,zero_add,add_zero,zero_mul]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · linear_combination h
  · linear_combination h

theorem retract_eq (h : L.Jets q v t) : L.retract q t = v := by
  obtain ⟨r,e⟩ := L.jets_iff.mp h
  have u := L.pivot r
  rw [retract,e,Ratios.Data.invUnit,dite_eq_left u,mul_assoc,u.mul_val_inv,mul_one]

def transport (h : L.Maps 0 q) (u : IsUnit L.d) (v : Rˣ) : Rˣ :=
  (v * (L.pivot h).unit) * u.unit⁻¹

theorem lift (h : L.Maps 0 q) (u : IsUnit L.d) (v : Rˣ) :
    L.Jets q v (L.transport h u v) := by
  refine L.jets_iff.mpr ⟨h,?_⟩
  rw [transport,Units.val_mul,mul_assoc,u.val_inv_mul,mul_one]
  rfl

end Fractional

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
