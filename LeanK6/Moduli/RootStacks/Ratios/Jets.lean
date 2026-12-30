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

public import LeanK6.Moduli.RootStacks.Ratios.Slopes
public import Mathlib.Algebra.DualNumber

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
open TrivSqZeroExt
open scoped DualNumber

def invUnit (u : R) := if e : IsUnit u then (↑e.unit⁻¹ : R) else 0

def origin (d : Data m R) (A B : Distance m) : R := d.read B.a A.a B.b

def finiteJet (d : Data m R) (A B : Distance m) (z : R) : DualNumber R :=
  inl (d.origin A B) + inl (d.slope A B) * (inl z + ε)

def infinityJet (d : Data m R) (A B : Distance m) : DualNumber R :=
  ε * invUnit (inl (d.slope A B) + inl (d.origin A B) * ε : DualNumber R)

variable {d : Data m R} {A B : Distance m}

theorem finite_snd (d : Data m R) (A B : Distance m) (z : R) :
    (d.finiteJet A B z).snd = d.slope A B := by
  simp only [finiteJet,snd_add,DualNumber.snd_mul,fst_add,fst_inl,snd_inl,
    DualNumber.snd_eps,DualNumber.fst_eps,zero_mul,add_zero,zero_add,mul_one]

theorem finite_at (h : d.Reads B.a A.a B.b u) (g : d.Reads B.a A.b B.b v)
    (p : d.Reads A.a k A.b w) :
    d.finiteJet A B w = inl (d.read B.a k B.b) + inr (d.slope A B) := by
  apply TrivSqZeroExt.ext
  · have e := (Reads.compose B.ne A.ne h g p).read_eq
    simp only [finiteJet,origin,slope,fst_add,fst_mul,fst_inl,fst_inr,
      DualNumber.fst_eps,add_zero,e,h.read_eq,g.read_eq]
  simp only [finite_snd,snd_add,snd_inl,snd_inr,zero_add]

theorem infinity_eq (e : d.slope A B * u = 1) :
    d.infinityJet A B = inr u := by
  let b : DualNumber R := inl (d.slope A B) + inl (d.origin A B) * ε
  have eb : b.fst = d.slope A B := by
    simp only [b,fst_add,fst_inl,fst_mul,DualNumber.fst_eps,mul_zero,add_zero]
  have hb : IsUnit b := isUnit_iff_isUnit_fst.mpr (eb.symm ▸ IsUnit.of_mul_eq_one_right _ ((mul_comm _ _).trans e))
  have p : b * inr u = ε := by
    apply TrivSqZeroExt.ext
    · simp only [fst_mul,fst_inr,mul_zero,DualNumber.fst_eps]
    simp only [DualNumber.snd_mul,eb,snd_inr,fst_inr,mul_zero,add_zero,e,DualNumber.snd_eps]
  change ε * invUnit b = _
  apply hb.mul_right_inj.mp
  rw [invUnit,dite_eq_left hb,mul_left_comm,hb.mul_val_inv,mul_one,p]

theorem infinity_snd (e : d.slope A B * u = 1) : (d.infinityJet A B).snd = u := by
  rw [infinity_eq e,snd_inr]

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
