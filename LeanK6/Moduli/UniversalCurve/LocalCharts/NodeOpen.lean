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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineOpen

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

open NodeAlgebra

variable (C : Seam d)

def nodeOpen : AffineOpen R where
  Source := Ring C.t
  free := NodeAlgebra.free C.t
  fp := finitely_presented C.t
  key :=
    (∏ b : {b : Fin m // b ∉ C.side},
      (1 - algebraMap R (Ring C.t) (C.invHigh b.val) * high C.t)) *
    (∏ a ∈ C.side, (1 - algebraMap R (Ring C.t) (C.low a) * low C.t))

variable [Algebra R B]

theorem node_open (f : Ring C.t →ₐ[R] B) :
    IsUnit (f (nodeOpen C).key) ↔
      Around (C.pull (algebraMap R B)) (f (high C.t)) (f (low C.t)) := by
  unfold nodeOpen
  simp only [map_mul,IsUnit.mul_iff,map_prod,IsUnit.prod_iff,map_sub,map_one,AlgHom.commutes,
    mem_univ,forall_const]
  constructor
  · rintro ⟨e,g⟩
    constructor
    · intro b hb
      rw [show (C.pull (algebraMap R B)).invHigh b = algebraMap R B (C.invHigh b)
        from ((C.upper hb).push _).read_eq]
      exact e ⟨b,hb⟩
    · intro a ha
      rw [show (C.pull (algebraMap R B)).low a = algebraMap R B (C.low a)
        from ((C.lower ha).push _).read_eq]
      exact g a ha
  · rintro ⟨e,g⟩
    constructor
    · intro b
      rw [← show (C.pull (algebraMap R B)).invHigh b.val = algebraMap R B (C.invHigh b.val)
        from ((C.upper b.property).push _).read_eq]
      exact e b.property
    · intro a ha
      rw [← show (C.pull (algebraMap R B)).low a = algebraMap R B (C.low a)
        from ((C.lower ha).push _).read_eq]
      exact g ha

theorem chart_ext {a b : (C.pull (algebraMap R B)).Chart} (h : a.x = b.x) (g : a.y = b.y) :
    a = b := by
  cases a
  cases b
  congr

def nodeEquiv :
    ((nodeOpen C).Coordinate →ₐ[R] B) ≃ (C.pull (algebraMap R B)).Chart :=
  ((nodeOpen C).property).trans {
    toFun := fun f => ⟨f.val (high C.t),f.val (low C.t),by
      rw [← map_mul,NodeAlgebra.product]
      exact (f.val.commutes C.t).trans (C.pull_t _).symm,
      ((node_open C f.val).mp f.property).2,((node_open C f.val).mp f.property).1⟩
    invFun := fun z => ⟨atPair C.t z.x z.y (z.product.trans (C.pull_t _)),by
      apply (node_open C _).mpr
      rw [at_high,at_low]
      exact ⟨z.outside,z.inside⟩⟩
    left_inv := fun f => by
      have e : f.val (high C.t) * f.val (low C.t) = algebraMap R B C.t := by
        rw [← map_mul,NodeAlgebra.product]
        exact f.val.commutes _
      exact Subtype.ext (NodeAlgebra.ext C.t (at_high _ _ _ e) (at_low _ _ _ e))
    right_inv := fun z =>
      let e := z.product.trans (C.pull_t (algebraMap R B))
      chart_ext C (at_high _ _ _ e) (at_low _ _ _ e) }

end AffineOpen

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
