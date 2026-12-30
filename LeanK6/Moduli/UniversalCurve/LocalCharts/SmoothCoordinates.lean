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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

def markSlot (T : Tree m) : Option (Fin m) → Slot T
  | some i => .input i
  | none => .output

theorem open_mark (hm : 2 ≤ m) (h : d.Fits T) (l : Option (Fin m)) :
    IsUnit (opening hm (Data.Moving.marked d l) (markSlot T l)) := by
  refine (opening_iff hm _ _).mpr ⟨h,?_⟩
  cases l with
  | some i =>
    have u : Input d i (T.marking hm (some i)) := frame_at h hm (some i)
    refine (input_iff _ u).mpr ⟨0,?_,by simp [InputOpen]⟩
    rw [add_zero]; exact u.finite
  | none =>
    refine (output_iff _ (frame_at h hm none)).mpr ⟨0,?_,by simp [OutputOpen]⟩
    rw [ReciprocalAt,Data.Moving.marked,zero_mul]

theorem line_dimension {ι : Type} [Fintype ι] (v : ι → R) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R (AffineOpen.line v).Coordinate := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  let a : Polynomial R := (AffineOpen.line v).key
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial R) (Localization.Away a) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away a
  have k := Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 R (Polynomial R)
    (Localization.Away a)
  rw [zero_add] at k
  exact k

theorem marked_dimension (hm : 2 ≤ m) (h : d.Fits T) (l : Option (Fin m)) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R (Coordinate hm h (markSlot T l)) := by
  cases l with
  | some i =>
    exact line_dimension (fun j : {j : Fin m // i ≠ j} => rate d i (T.marking hm (some i)) j.val)
  | none =>
    let A := T.marking hm none
    exact line_dimension (fun j => d.read A.a j A.b)

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
