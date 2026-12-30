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

public import LeanK6.Rigidity.Coinvariants.Content
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {a : J →ₐ[ℂ] End ℂ X} {b : J →ₐ[ℂ] End ℂ Y} {q : X →ₗ[ℂ] Y} {B : Label ℂ J}

structure Factor (a : J →ₐ[ℂ] End ℂ X) (b : J →ₐ[ℂ] End ℂ Y) (q : X →ₗ[ℂ] Y)
    (B : Label ℂ J) where
  π : X →ₗ[ℂ] B.X
  into : B.X →ₗ[ℂ] Y
  surj : Function.Surjective π
  inj : Function.Injective into
  first : Equivariant a B.act π
  last : Equivariant B.act b into
  value : ∀ x, into (π x) = q x

def one (p : List ι) :
    Factor (wordOf C p).act (diskAct C T) (single C T p) (homogeneous C T p) where
  π := pass C T p
  into := (part C T (tally p)).subtype
  surj := onto C T p
  inj := Submodule.subtype_injective _
  first := linear C T p
  last _ _ := rfl
  value _ := rfl

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {c : J →ₐ[ℂ] End ℂ V} {d : J →ₐ[ℂ] End ℂ W} {w : V →ₗ[ℂ] W} {D : Label ℂ J}

def Factor.prod (F : Factor a b q B) (G : Factor c d w D) :
    Factor (pair a c) (pair b d) (TensorProduct.map q w) (tensor B D) where
  π := TensorProduct.map F.π G.π
  into := TensorProduct.map F.into G.into
  surj := TensorProduct.map_surjective F.surj G.surj
  inj := TensorProduct.map_injective_of_flat_flat _ _ F.inj G.inj
  first := pair_map _ _ _ _ _ _ F.first G.first
  last := pair_map _ _ _ _ _ _ F.last G.last
  value x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      change F.into (F.π x) ⊗ₜ[ℂ] G.into (G.π y) = q x ⊗ₜ[ℂ] w y
      rw [F.value,G.value]
    | add _ _ h k => simp only [map_add,h,k]

def factors : ∀ m, (pieces C T m).index → Label ℂ J
  | 0, p => homogeneous C T p
  | m+1, i => tensor (homogeneous C T i.1) (factors m i.2)

def many : ∀ m (i : (pieces C T m).index),
    Factor ((multiAction C T m).src i) (multiAction C T m).dst ((pieces C T m).q i)
      (factors C T m i)
  | 0, p => one C T p
  | m+1, i => (one C T i.1).prod (many m i.2)

end LeanK6.Divisibility.Coinvariants
end
