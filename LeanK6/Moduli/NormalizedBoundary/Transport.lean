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

public import LeanK6.Moduli.NormalizedBoundary.Chart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Slice
open Normalization Moduli Moduli.Tree
open scoped Classical

variable {m r : ℕ} {T U V : Tree m}
variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
variable [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ B]
variable {x : Slice T r R} {y : Slice U r R} {z : Slice V r R}

theorem Arrow.weighted [Fact (2 ≤ m)] (u : Arrow x y) (D : Cut m) (a : R) :
    a * x.sectionVal (.inr D) = 0 ↔ a * y.sectionVal (.inr D) = 0 := by
  rw [← u.sections,mul_left_comm]
  constructor
  · intro h
    exact (u.scale (.inr D)).isUnit.mul_left_cancel (h.trans (mul_zero _).symm)
  · intro h
    rw [h,mul_zero]

namespace Lifts

def push (φ : R →ₐ[ℂ] S) (p : Lifts x) : Lifts (x.push φ.toRingHom) :=
  ⟨φ.toRingHom.comp p.val,by
    rw [RingHom.comp_assoc,p.property,eval_push]
    rfl⟩

theorem push_components (φ : R →ₐ[ℂ] S) (p : Lifts x) :
    (push φ p).components = p.components.map φ.toRingHom := rfl

theorem push_id (p : Lifts x) : push (AlgHom.id ℂ R) p = p := rfl

theorem push_comp (φ : R →ₐ[ℂ] S) (ψ : S →ₐ[ℂ] B) (p : Lifts x) :
    push ψ (push φ p) = push (ψ.comp φ) p := rfl

variable [Fact (2 ≤ m)]

def change (u : Arrow x y) : Lifts x ≃ Lifts y :=
  (normalizedPoints x).trans ((show Selection x ≃ Selection y from {
    toFun e := ⟨e.val,fun D => (u.weighted D _).mp (e.property D)⟩
    invFun e := ⟨e.val,fun D => (u.weighted D _).mpr (e.property D)⟩
    left_inv _ := rfl
    right_inv _ := rfl }).trans (normalizedPoints y).symm)

theorem change_components (u : Arrow x y) (p : Lifts x) :
    (change u p).components = p.components :=
  components_inverse _

theorem change_unique (u : Arrow x y) (p : Lifts x) (q : Lifts y) :
    change u p = q ↔ p.components = q.components := by
  rw [← change_components u p]
  exact ⟨fun h => congrArg components h,ext⟩

theorem change_id (p : Lifts x) : change (Arrow.id x) p = p :=
  ext (change_components _ _)

theorem change_join (u : Arrow x y) (v : Arrow y z) (p : Lifts x) :
    change v (change u p) = change (u.join v) p := by
  apply ext
  rw [change_components,change_components,change_components]

theorem change_push (φ : R →ₐ[ℂ] S) (u : Arrow x y) (p : Lifts x) :
    push φ (change u p) = change (Arrow.push φ u) (push φ p) := by
  apply ext
  rw [push_components,change_components,change_components,push_components]

end Lifts

end LeanK6.Divisibility.RootAlgebra.Slice
end
