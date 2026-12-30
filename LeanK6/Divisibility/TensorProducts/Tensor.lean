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

public import LeanK6.Divisibility.TensorProducts.Atom
public import LeanK6.Divisibility.TensorProducts.Twist
public import LeanK6.Divisibility.TensorProducts.Allows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Tensor products of exterior covers. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}


variable {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
theorem Tile.arrange_mem (X Y : Tile b hb) :
    (perm (Local p) (X.arrange Y) : Matrix ((X.join Y).out hs he).V (Letter.tensor be hbe (read_valid be hbe) (X.out hs he) (Y.out hs he)).V (Local p)) ∈ Maps (Letter.tensor be hbe (read_valid be hbe)
      (X.out hs he) (Y.out hs he)) ((X.join Y).out hs he) := by
  constructor
  · rintro ⟨g,h⟩
    have r := tensor_merge X.L.R.mat X.R.R.mat Y.L.R.mat Y.R.R.mat
      (comul (read b) g) (comul (read b) h)
    let e := turn X.L.V X.R.V Y.L.V Y.R.V
    change perm (Local p) e * combine (fun i : ι × ι => X.L.R.mat i.1 ⊗ₖ X.R.R.mat i.2)
      (fun i => Y.L.R.mat i.1 ⊗ₖ Y.R.R.mat i.2) (comul (read be) (g,h)) =
      ((combine X.L.R.mat Y.L.R.mat (comul (read b) g)) ⊗ₖ
        (combine Y.R.R.mat X.R.R.mat (comul (read b) h))) * perm (Local p) e
    rw [he,← r,Matrix.mul_assoc _ (perm (Local p) _) (perm (Local p) _),perm_inverse,Matrix.mul_one]
    rfl
  · rintro ⟨g,h⟩
    have r := tensor_merge X.L.A.mat (flipA (read b) X.R.A.mat) Y.L.A.mat (flipA (read b) Y.R.A.mat)
      (fun i j => (t.mulCoeff i j g : (Local p))) (fun i j => (t.mulCoeff j i h : (Local p)))
    let e := turn X.L.V X.R.V Y.L.V Y.R.V
    change perm (Local p) e * combine (fun i : ι × ι => X.L.A.mat i.1 ⊗ₖ flipA (read b) X.R.A.mat i.2)
      (fun i => Y.L.A.mat i.1 ⊗ₖ flipA (read b) Y.R.A.mat i.2)
      (fun i j => ((times t t).mulCoeff i j (g,h) : (Local p))) =
      ((combine X.L.A.mat Y.L.A.mat (fun i j => (t.mulCoeff i j g : (Local p)))) ⊗ₖ
        (flipA (read b) (fun k => combine Y.R.A.mat X.R.A.mat
          (fun i j => (t.mulCoeff i j k : (Local p)))) h)) * perm (Local p) e
    simp only [times,Nat.cast_mul]
    rw [reversed_merge b hb,← r,Matrix.mul_assoc _ (perm (Local p) _) (perm (Local p) _),perm_inverse,Matrix.mul_one]

def Tile.axis (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    {y : Slot (ι × ι) → (Local p)} (hee : y = grid (read b) (cop (read b)))
    (X Y : Tile b hb) : ((X.out hs hee).V × (Y.out hs hee).V) ≃ ((X.join Y).out hs hee).V :=
  X.arrange Y

namespace Cover
variable {U V W Z : Letter.{0} (times t t) (read be)}
    (S : Cover hb hs he U) (T : Cover hb hs he V) (L : Cover hb hs he W) (P : Cover hb hs he Z)

def tensor : Cover hb hs he (Letter.tensor be hbe (read_valid be hbe) U V) where
  I := S.I × T.I
  tile i := (S.tile i.1).join (T.tile i.2)
  inc i := (S.inc i.1 ⊗ₖ T.inc i.2) * perm (Local p) (Tile.axis hs he (S.tile i.1) (T.tile i.2)).symm
  proj i := perm (Local p) (Tile.axis hs he (S.tile i.1) (T.tile i.2)) * (S.proj i.1 ⊗ₖ T.proj i.2)
  inc_mem i := by
    refine Maps.comp (Maps.tensor be hbe (S.inc_mem i.1) (T.inc_mem i.2)) ?_
    exact maps_inverse (Tile.arrange_mem (hs:=hs) (he:=he) be hbe _ _)
      (perm_inverse _ _) (perm_cancel _ _)
  proj_mem i := Maps.comp (Tile.arrange_mem be hbe (S.tile i.1) (T.tile i.2))
    (Maps.tensor be hbe (S.proj_mem i.1) (T.proj_mem i.2))
  split i := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _),← Matrix.mul_kronecker_mul,S.split,
      T.split, Matrix.one_kronecker_one,Matrix.one_mul,perm_cancel]
  off i j h := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _),← Matrix.mul_kronecker_mul]
    by_cases e : i.1 = j.1
    · rw [T.off _ _ (fun g => h (Prod.ext e g)),Matrix.kronecker_zero,Matrix.zero_mul,Matrix.mul_zero]
    · rw [S.off _ _ e, Matrix.zero_kronecker,Matrix.zero_mul,Matrix.mul_zero]
  total := by
    rw [Fintype.sum_prod_type]
    have h0 : ((∑ i, S.inc i * S.proj i) ⊗ₖ (∑ j, T.inc j * T.proj j)) =
        (1 : Matrix (U.V × V.V) (U.V × V.V) (Local p)) := by
      rw [S.total,T.total,Matrix.one_kronecker_one]
    refine Eq.trans ?_ h0
    have expand : ((∑ i, S.inc i * S.proj i) ⊗ₖ (∑ j, T.inc j * T.proj j)) =
        ∑ i, ∑ j, (S.inc i * S.proj i) ⊗ₖ (T.inc j * T.proj j) := by
      ext x y
      simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [expand]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (perm (Local p) _),perm_inverse,Matrix.one_mul,
      Matrix.mul_kronecker_mul]

variable {N : ℕ} (Q : Central b hb N)
theorem cost_tensor (f : Maps U W) (g : Maps V Z)
    (tw : Tile.TensorRule t (read b) := Tile.tensor_of_turn t (read b)) :
    S.cost Q L f + T.cost Q P g ≤ (S.tensor be hbe T).cost Q (L.tensor be hbe P)
      ⟨f.val ⊗ₖ g.val,Maps.tensor be hbe f.property g.property⟩ := by
  let r := S.cost Q L f + T.cost Q P g
  let A := S.admitted Q L f
  let B := T.admitted Q P g
  suffices h : (S.tensor be hbe T).Allows Q (L.tensor be hbe P) r (f.val ⊗ₖ g.val) from
    (((S.tensor be hbe T).allows_iff Q (L.tensor be hbe P) _ _).mp h).choose_spec
  rintro ⟨i,j⟩ ⟨k,l⟩
  change Admits Q ((S.tile i).join (T.tile j)) ((L.tile k).join (P.tile l)) _
    (perm (Local p) (Tile.axis hs he (L.tile k) (P.tile l)) * (L.proj k ⊗ₖ P.proj l) *
      (f.val ⊗ₖ g.val) * ((S.inc i ⊗ₖ T.inc j) * perm (Local p) (Tile.axis hs he (S.tile i) (T.tile j)).symm))
  rw [Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),← Matrix.mul_kronecker_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),← Matrix.mul_kronecker_mul]
  exact (A i k).product (B j l) tw

end Cover
end LeanK6.TraceBounds.External
