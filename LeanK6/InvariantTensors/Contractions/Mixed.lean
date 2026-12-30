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

public import LeanK6.InvariantTensors.Contractions.Polar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# From homogeneous GL invariants to multilinear mixed tensors

The tensor space is a direct sum over operation labels. Polarization splits into one
restriction for each ordered list of operations, including repeated labels and terms
which vanish by scalar balance.
-/

noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing Polar MvPolynomial

variable {I J : Type*} (d : I → ℕ) (s t : J → List I) {p : ℕ} [Fact p.Prime]

abbrev PairIndex (j : J) := WordIndex d (t j) × WordIndex d (s j)

def block (g : IntegralGauge p d) (j : J) (x y : PairIndex d s t j) : PadicAlgCl p :=
  (∏ i, matrixAt d g.val ((t j).get i) true (x.1 i) (y.1 i)) *
  (∏ i, matrixAt d g.val ((s j).get i) false (y.2 i) (x.2 i))

open Classical in
def coordAction (g : IntegralGauge p d) (x y : Coefficient d s t) : PadicAlgCl p :=
  if he : y.1 = x.1 then block d s t g x.1 x.2 (he ▸ y.2) else 0

theorem on_block (g : IntegralGauge p d) (j : J) (u v : PairIndex d s t j) :
    coordAction d s t g ⟨j,u⟩ ⟨j,v⟩ = block d s t g j u v := by
  simp [coordAction]

variable [Fintype J]

theorem row_substitution (g : IntegralGauge p d) (x : Coefficient d s t) :
    (row p d s t g x).map (integers p).subtype =
      ∑ y, C (coordAction d s t g x y) * X y := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
  · cases x with
    | mk j u =>
      simp only [row,map_sum,map_mul,map_C,map_X,map_prod,Fintype.sum_prod_type,on_block,block]
      rfl
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro v _
    simp [coordAction,hj]

theorem action_substitution (g : IntegralGauge p d) (P : Ambient p (Coefficient d s t)) :
    (action p d s t g P).map (integers p).subtype =
      substitute (coordAction d s t g) (P.map (integers p).subtype) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [action,eval₂Hom_C,map_C,substitute]
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X P i hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul]
    congr 1
    rw [map_X,action,eval₂Hom_X',row_substitution,substitute,eval₂Hom_X']

variable {r : ℕ}

abbrev Slice (j : Fin r → J) := ∀ i, PairIndex d s t (j i)

def together (j : Fin r → J) (u : Slice d s t j) :
    Fin r → Coefficient d s t := fun i => ⟨j i,u i⟩

def unbundle : (Σ j : Fin r → J, Slice d s t j) ≃ (Fin r → Coefficient d s t) where
  toFun z := together d s t z.1 z.2
  invFun w := ⟨fun i => (w i).1,fun i => (w i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Invariant (j : Fin r → J) (T : Slice d s t j → PadicAlgCl p) : Prop :=
  ∀ (g : IntegralGauge p d) u,
    (∑ v, T v * ∏ i, block d s t g (j i) (v i) (u i)) = T u

theorem restrict_to_block (T : (Fin r → Coefficient d s t) → PadicAlgCl p)
    (h : ∀ g : IntegralGauge p d, pull (coordAction d s t g) T = T)
    (j : Fin r → J) :
    Invariant d s t j (T ∘ together d s t j) := by
  classical
  intro g u
  have he := congrFun (h g) (together d s t j u)
  rw [pull,← (unbundle d s t).sum_comp,Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at he
  · simpa only [unbundle,Equiv.coe_fn_mk,together,on_block,Function.comp_def] using he
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro v _
    obtain ⟨i,hi⟩ : ∃ i, j i ≠ z i := Function.ne_iff.mp hz.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [unbundle,together,coordAction,hi]),
      mul_zero]

def piece (P : Ambient p (Coefficient d s t)) (j : Fin r → J) :
    Slice d s t j → PadicAlgCl p :=
  polar (P.map (integers p).subtype) ∘ together d s t j

theorem invariant_piece (P : Ambient p (Coefficient d s t)) (hp : P.IsHomogeneous r)
    (hf : Fixed (action p d s t) P) (j : Fin r → J) :
    Invariant d s t j (piece d s t P j) := by
  apply restrict_to_block
  intro g
  apply polar_invariant _ (hp.map (integers p).subtype)
  rw [← action_substitution,hf g]

theorem piece_entry (P : Ambient p (Coefficient d s t)) (j : Fin r → J) (v : Slice d s t j) :
    PolarEntry (finiteValue p) (Fintype.card (Coefficient d s t)) r (piece d s t P j v) :=
  polar_entry P (together d s t j v)

def copies (a : Coefficient d s t → PadicAlgCl p) (j : Fin r → J)
    (v : Slice d s t j) := ∏ i, a ⟨j i,v i⟩

theorem assemble (a : Coefficient d s t → PadicAlgCl p) (P : Ambient p (Coefficient d s t))
    (hp : P.IsHomogeneous r) :
    atTuple p a P = ∑ j : Fin r → J, ∑ v, piece d s t P j v * copies d s t a j v := by
  rw [diagonal_value P hp,← (unbundle d s t).sum_comp,Fintype.sum_sigma]
  rfl

end LeanK6.IntegralTensors.Orbit
