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

public import LeanK6.Moduli.Relabeling.Frames
public import LeanK6.Moduli.Relabeling.BranchAction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

variable (σ : Equiv.Perm (Fin m))

def move (x : Framed m r S) : Framed m r S := ⟨tree σ x.tree,reframe σ x.value⟩

def moveFunctor (r : ℕ) [NeZero r] (S : Site) : Framed m r S ⥤ Framed m r S where
  obj := move σ
  map u := arrows σ u
  map_id _ := rfl
  map_comp _ _ := rfl

omit [NeZero r] in
theorem move_pull (f : T ⟶ S) (x : Framed m r S) :
    (move σ x).pull f = move σ (x.pull f) :=
  congrArg (Framed.mk (tree σ x.tree)) (reframe_push σ x.value f.unop.hom.toRingHom)

def relabel (r : ℕ) [NeZero r] : Action m r where
  app := moveFunctor σ r
  pull := move_pull σ
  natural {S T} f {x y} a := by
    refine Framed.hom_ext (x := (move σ x).pull f) (y := move σ (y.pull f)) ?_
    intro k
    rw [Framed.scale_comp,Framed.scale_comp,Framed.scale_eqToHom,Framed.scale_eqToHom,
      mul_one,one_mul]
    rfl

theorem carries (r : ℕ) [NeZero r] (D : Cut m) : (relabel σ r).Carries D (cut σ D) := by
  intro S x
  unfold ZeroAt
  exact (congrArg (· = 0) (reframe_section σ x.value (.inr D))).symm.to_iff

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
