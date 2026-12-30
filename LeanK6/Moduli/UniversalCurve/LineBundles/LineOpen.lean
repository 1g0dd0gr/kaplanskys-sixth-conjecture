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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineOpen

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

namespace AffineOpen

open Polynomial

variable {ι : Type} [Fintype ι]

def line (v : ι → R) : AffineOpen R where
  Source := R[X]
  free := inferInstance
  fp := inferInstance
  key := ∏ i, (1 - C (v i) * X)

variable [Algebra R B]

theorem line_open (v : ι → R) (f : R[X] →ₐ[R] B) :
    IsUnit (f (line v).key) ↔ ∀ i, IsUnit (1 - algebraMap R B (v i) * f X) := by
  change IsUnit (f (∏ i, (1 - C (v i) * X))) ↔ _
  simp only [map_prod,IsUnit.prod_iff,map_sub,map_one,map_mul,mem_univ,forall_const]
  exact forall_congr' fun i => by rw [show f (C (v i)) = algebraMap R B (v i) from f.commutes _]

def lineEquiv (v : ι → R) (P : B → Prop)
    (l : ∀ x, P x ↔ ∀ i, IsUnit (1 - algebraMap R B (v i) * x)) :
    ((line v).Coordinate →ₐ[R] B) ≃ {x : B // P x} :=
  ((line v).property).trans {
    toFun := fun f => ⟨f.val X,(l _).mpr ((line_open v f.val).mp f.property)⟩
    invFun := fun x => ⟨aeval x.val,(line_open v (aeval x.val)).mpr
      (by rw [aeval_X]; exact (l _).mp x.property)⟩
    left_inv := fun _ => Subtype.ext (Polynomial.algHom_ext (aeval_X _))
    right_inv := fun _ => Subtype.ext (aeval_X _) }

def inputOpen (d : Data m R) (i : Fin m) (A : Distance m) : AffineOpen R :=
  line (fun j : {j : Fin m // i ≠ j} => rate d i A j.val)

def outputOpen (d : Data m R) (A : Distance m) : AffineOpen R :=
  line (fun j => d.read A.a j A.b)

def inputEquiv (h : Input d i A) :
    ((inputOpen d i A).Coordinate →ₐ[R] B) ≃
      {x : B // InputOpen (d.push (algebraMap R B)) i A x} :=
  lineEquiv (fun j : {j : Fin m // i ≠ j} => rate d i A j.val) _ (by
    intro x
    constructor
    · intro l j
      rw [← rate_push h _ j.property]
      exact l j.property
    · intro l j g
      rw [rate_push h _ g]
      exact l ⟨j,g⟩)

def outputEquiv (h : Output d A) :
    ((outputOpen d A).Coordinate →ₐ[R] B) ≃
      {x : B // OutputOpen (d.push (algebraMap R B)) A x} :=
  lineEquiv (fun j => d.read A.a j A.b) _ (by
    intro x
    exact forall_congr' fun j => by rw [(Data.Reads.push (h j) (algebraMap R B)).read_eq])

end AffineOpen

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
