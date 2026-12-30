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

public import LeanK6.InvariantTensors.Contractions.Mixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Polarized mixed tensors and contraction by port permutations

Each position of each copy of an input or output word is an independent port. A
placement consists of the two numberings of these ports by rank and occurrence. Thus
every retained permutation tuple gives a matching of the entries of the tuple. This
formulation allows different mixed arities and numbers of occurrences, as well as zero
spaces and contractions with no ports.
-/

noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing Permutation MvPolynomial
variable {I J : Type*} (d : I → ℕ) (s t : J → List I)
    {p : ℕ} [Fact p.Prime] {r n : ℕ} (j : Fin r → J) (F : Frame n)

abbrev Port := Σ i : Fin r, Fin (s (j i)).length
def label (x : Port s j) : I := (s (j x.1)).get x.2
abbrev Values := ∀ x : Port s j, Fin (d (label s j x))
abbrev Position := Σ c : Fin F.factors, Fin (F.size c)

structure Placement where
  color : Fin F.factors ≃ I
  dim : ∀ c, F.rank c = d (color c)
  outputs : Position F ≃ Port t j
  inputs : Position F ≃ Port s j
  out_label : ∀ z, label t j (outputs z) = color z.1
  in_label : ∀ z, label s j (inputs z) = color z.1

def splitPorts : Slice d s t j ≃ Values d t j × Values d s j where
  toFun v := (fun z => (v z.1).1 z.2,fun z => (v z.1).2 z.2)
  invFun w := fun i => (fun k => w.1 ⟨i,k⟩,fun k => w.2 ⟨i,k⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def unpack (e : Position F ≃ Port s j) (h : ∀ z, F.rank z.1 = d (label s j (e z))) :
    F.Word ≃ Values d s j :=
  (Equiv.piCurry (fun c (_ : Fin (F.size c)) => Fin (F.rank c))).symm.trans
    (Equiv.piCongr e (fun z => finCongr (h z)))

namespace Placement
variable {d s t j F} (B : Placement d s t j F)

def unpackOut : F.Word ≃ Values d t j :=
  unpack d t j F B.outputs (fun z => by rw [B.out_label,B.dim])

def unpackIn : F.Word ≃ Values d s j :=
  unpack d s j F B.inputs (fun z => by rw [B.in_label,B.dim])

/-- First the output indices (column), then the input indices (row). -/
def mixed : (F.Word × F.Word) ≃ Slice d s t j :=
  (B.unpackOut.prodCongr B.unpackIn).trans (splitPorts d s t j).symm

/-- The index matching for the i-th permutation term. -/
def wired (i : Fin n) (w : F.Word) := B.mixed (w,F.applyPerm i w)

theorem matching (i : Fin n) (w : F.Word) (z : Position F) :
    ((splitPorts d s t j (B.wired i w)).1 (B.outputs z)).val =
      ((splitPorts d s t j (B.wired i w)).2
        (B.inputs ⟨z.1,F.perm i z.1 z.2⟩)).val := by
  change (B.unpackOut w (B.outputs z)).val =
    (B.unpackIn (F.applyPerm i w) (B.inputs ⟨z.1,F.perm i z.1 z.2⟩)).val
  simp only [unpackOut,unpackIn,unpack,Equiv.trans_apply,Equiv.piCongr_apply_apply,
    finCongr_apply]
  change (w z.1 z.2).val = (w z.1 ((F.perm i z.1).symm (F.perm i z.1 z.2))).val
  rw [Equiv.symm_apply_apply]

/-- Sum over output indices only, propagating each index along the
wire of its color to the input port matched by the permutation. -/
def contraction (a : Coefficient d s t → PadicAlgCl p) (i : Fin n) :=
  ∑ w : F.Word, copies d s t a j (B.wired i w)

def reordered (T : Slice d s t j → PadicAlgCl p) : Matrix F.Word F.Word (PadicAlgCl p) :=
  Matrix.of fun b c => T (B.mixed (c,b))

theorem pairing (a : Coefficient d s t → PadicAlgCl p) (i : Fin n) :
    (∑ c : F.Word, ∑ b : F.Word, (F.units i b c : PadicAlgCl p) *
      copies d s t a j (B.mixed (c,b))) = B.contraction a i := by
  classical
  unfold contraction
  apply Finset.sum_congr rfl
  intro c _
  simp only [Frame.units,apply_ite (Int.cast : ℤ → PadicAlgCl p),Int.cast_one,Int.cast_zero,
    ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,wired]

theorem evaluate (a : Coefficient d s t → PadicAlgCl p) (T : Slice d s t j → PadicAlgCl p)
    (c : Fin n → PadicAlgCl p) (h : B.reordered T = F.operator c) :
    (∑ v, T v * copies d s t a j v) = ∑ i, B.contraction a i * c i := by
  rw [← B.mixed.sum_comp,Fintype.sum_prod_type]
  have he (x y : F.Word) : T (B.mixed (x,y)) = ∑ i, (F.units i y x : PadicAlgCl p) * c i :=
    congrArg (fun M => M y x) h
  simp only [he,Finset.sum_mul,← B.pairing]
  rw [Finset.sum_comm (f := fun i x => ∑ y,
    (F.units i y x : PadicAlgCl p) * copies d s t a j (B.mixed (x,y)) * c i)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_right_comm]

end Placement

end LeanK6.IntegralTensors.Orbit
