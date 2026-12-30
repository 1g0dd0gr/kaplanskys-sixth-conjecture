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

public import LeanK6.ColoredSpheres.RelativeHomology.FamilyInvariants

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Hopf actions on the leaves and total space of a simultaneous
presentation, and their tensor product. -/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Family
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
variable {J : Type v} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "V₀" => fun p => Label.X (wordOf C p)
local notation "B" => DiskAlg C T

structure Action (J : Type v) [Ring J] [HopfAlgebra k J] (P : Pieces k) where
  src : ∀ i, J →ₐ[k] Module.End k (P.leaf i)
  dst : J →ₐ[k] Module.End k P.total
  q : ∀ i, Equivariant (src i) dst (P.q i)
  moves : ∀ {i j} (f : P.leaf i ≃ₗ[k] P.leaf j), f ∈ P.moves i j →
    Equivariant (src i) (src j) f.toLinearMap

def Action.pairing {P Q : Pieces k} (a : Action J P) (b : Action J Q) :
    Action J (prod P Q) where
  src i := pair (a.src i.1) (b.src i.2)
  dst := pair a.dst b.dst
  q i := pair_map _ _ _ _ _ _ (a.q i.1) (b.q i.2)
  moves := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h ⟨f,hf,g,hg,rfl⟩
    exact pair_map _ _ _ _ _ _ (a.moves f hf) (b.moves g hg)

def diskAction : Action J (disk C T) where
  src p := (wordOf C p).act
  dst := diskAct C T
  q := single_equiv C T
  moves := fun f hf => Walk.equiv (C:=C) (T:=T) (f:=f) hf

def multiAction : ∀ m : ℕ, Action J (pieces C T m)
  | 0 => diskAction C T
  | m+1 => (diskAction C T).pairing (multiAction m)

open LeanK6.TraceBounds.AntipodeTrace
variable (m : ℕ) (μ : Integral k J) {M : Type w} [AddCommGroup M] [Module k M]
local notation "Uₘ" => (pieces C T m)
local notation "Aₘ" => (multiAction C T m)
local notation "Wₘ" => fun i => invSpace (Action.src (multiAction C T m) i)

theorem descend (F : ∀ i, Wₘ i →ₗ[k] M)
    (h : follows Uₘ (Aₘ).src (Aₘ).moves F) :
    ∃! G : (pieces C T m).total →ₗ[k] M, G.comp ((Aₘ).dst μ.e) = G ∧
      ∀ i (x : Wₘ i), G ((Uₘ).q i x.val) = F i x :=
  inv_factor_unique Uₘ μ (Aₘ).src (Aₘ).dst (Aₘ).q (Aₘ).moves F (pieces_descend C T m) h

end LeanK6.PeriodMaps.Family

