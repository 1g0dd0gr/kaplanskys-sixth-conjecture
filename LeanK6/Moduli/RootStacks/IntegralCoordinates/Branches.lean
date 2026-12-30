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

public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Split
public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Unique
public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Normal
public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootAlgebra.Slice
open Normalization Moduli Moduli.Tree
open scoped Classical

variable {m : ℕ} (T : Tree m) (r : ℕ)

def cutParameter (D : Cut m) : Ring T r := (universal T r).sectionVal (.inr D)

theorem cut_zero (D : Cut m) : cutParameter T r D ∈ seamIdeal T r D :=
  Ideal.subset_span (Set.mem_singleton _)

def normalization : Normalized (seamIdeal T r) ≃+* Pieces (seamIdeal T r) :=
  splitClosure (seamIdeal T r) (cutParameter T r) (cut_zero T r)
    (seam_separate T r) (seam_normal T r)

theorem normalization_apply (a : Ring T r) :
    normalization T r (Normalization.restrict (seamIdeal T r) a) =
      fun D => Ideal.Quotient.mk (seamIdeal T r D) a :=
  split_restrict (seamIdeal T r) (cutParameter T r) (cut_zero T r)
    (seam_separate T r) (seam_normal T r) a

def branchMap (D : Cut m) : Normalized (seamIdeal T r) →+* (Ring T r ⧸ seamIdeal T r D) :=
  (Pi.evalRingHom (fun i => Ring T r ⧸ seamIdeal T r i) D).comp
    (normalization T r).toRingHom

theorem branch_apply (D : Cut m) (a : Ring T r) :
    branchMap T r D (Normalization.restrict (seamIdeal T r) a) =
      Ideal.Quotient.mk (seamIdeal T r D) a :=
  congrFun (normalization_apply T r a) D

variable {T r} {S : Type} [CommRing S] [Algebra ℂ S]

def OnBranch (D : Cut m) (x : Slice T r S) : Prop :=
  ∃! g : Normalized (seamIdeal T r) →+* S,
    g.comp (Normalization.restrict (seamIdeal T r)) = x.eval.toRingHom ∧
      RingHom.ker (branchMap T r D) ≤ RingHom.ker g

theorem branch_iff [NeZero r] (D : Cut m) (x : Slice T r S) :
    OnBranch D x ↔ Contains (ordinary T r D).radical x := by
  rw [ordinary,(boundary_ideal T r D).2]
  exact unique_over_component _ _ _ (branch_apply T r D) x.eval.toRingHom

end LeanK6.Divisibility.RootAlgebra.Slice
end
