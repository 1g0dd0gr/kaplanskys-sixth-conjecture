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

public import LeanK6.InvariantTensors.StructureConstants.Associator
public import LeanK6.InvariantTensors.StructureConstants.Mark

/-! # Structural coordinates for the two crossing signs, units, cups and caps -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit Matrix

variable {I S k : Type} [Field k]

def single (n : I → ℕ) (i : I) : Fin (n i) ≃ WordIndex n [i] :=
  (Equiv.piUnique (fun j : Fin 1 => Fin (n ([i].get j)))).symm

theorem word_single (n : I → ℕ) (i : I) (X : Blocks n k) :
    (wordAction n [i] X).submatrix (single n i) (single n i) = X i := by
  ext u v
  change (∏ t : Fin 1, X ([i].get t) (single n i u t) (single n i v t)) = _
  rw [Fintype.prod_unique]
  rfl

theorem move_single (n : I → ℕ) (u v : I) (X Y : Blocks n k)
    (A : Matrix (WordIndex n [u]) (WordIndex n [v]) k) :
    (wordAction n [u] X * A * wordAction n [v] Y).submatrix
        (single n u) (single n v) =
      X u * A.submatrix (single n u) (single n v) * Y v := by
  rw [← word_single n u X,← word_single n v Y,submatrix_mul_equiv,submatrix_mul_equiv]

namespace Shape
variable [Fintype S] (D : Shape S) (F : Rules S)

def crossing (x : D.Entry F → k) (a b c : S) :=
  (layer F.n D.src D.tgt x (.braid a b c false)).submatrix
    (single F.n (b,a,c)) (single F.n (a,b,c))

def uncrossing (x : D.Entry F → k) (a b c : S) :=
  (layer F.n D.src D.tgt x (.braid a b c true)).submatrix
    (single F.n (a,b,c)) (single F.n (b,a,c))

def inclusion (x : D.Entry F → k) (m : Mark S) (i : Fin (F.n (D.label m))) :=
  D.up F x m (single F.n (D.label m) i) (emptyIndex F)

def projection (x : D.Entry F → k) (m : Mark S) (i : Fin (F.n (D.label m))) :=
  D.down F x m (emptyIndex F) (single F.n (D.label m) i)

theorem crossing_move (x : D.Entry F → k) (g : GaugeIndex F.n → k) (a b c : S) :
    D.crossing F (transformed F.n D.src D.tgt x g) a b c =
      mats F.n g true (b,a,c) * D.crossing F x a b c * mats F.n g false (a,b,c) := by
  rw [crossing,transformed_layer]
  exact move_single F.n (b,a,c) (a,b,c) (mats F.n g true) (mats F.n g false) _

theorem uncrossing_move (x : D.Entry F → k) (g : GaugeIndex F.n → k) (a b c : S) :
    D.uncrossing F (transformed F.n D.src D.tgt x g) a b c =
      mats F.n g true (a,b,c) * D.uncrossing F x a b c * mats F.n g false (b,a,c) := by
  rw [uncrossing,transformed_layer]
  exact move_single F.n (a,b,c) (b,a,c) (mats F.n g true) (mats F.n g false) _

theorem inclusion_move (x : D.Entry F → k) (g : GaugeIndex F.n → k) (m : Mark S)
    (i : Fin (F.n (D.label m))) :
    D.inclusion F (transformed F.n D.src D.tgt x g) m i =
      ∑ j, mats F.n g true (D.label m) i j * D.inclusion F x m j := by
  rw [inclusion,up_move,Matrix.mul_apply,← Equiv.sum_comp (single F.n (D.label m))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· * D.inclusion F x m j) (congrArg (fun M => M i j)
    (word_single F.n (D.label m) (mats F.n g true)))

theorem projection_move (x : D.Entry F → k) (g : GaugeIndex F.n → k) (m : Mark S)
    (i : Fin (F.n (D.label m))) :
    D.projection F (transformed F.n D.src D.tgt x g) m i =
      ∑ j, D.projection F x m j * mats F.n g false (D.label m) j i := by
  rw [projection,down_move,Matrix.mul_apply,← Equiv.sum_comp (single F.n (D.label m))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (D.projection F x m j * ·) (congrArg (fun M => M j i)
    (word_single F.n (D.label m) (mats F.n g false)))

theorem bubble_sum (x : D.Entry F → k) (m : Mark S) :
    D.bubble F x m = ∑ i, D.projection F x m i * D.inclusion F x m i := by
  rw [bubble,Matrix.mul_apply,← Equiv.sum_comp (single F.n (D.label m))]
  rfl

end Shape
end LeanK6.Structure
