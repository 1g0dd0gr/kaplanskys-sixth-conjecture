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

public import LeanK6.Moduli.Relabeling.LiftSquare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 68000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

variable {x y : Local m r S} {x' y' : Local m r T}

theorem local_onto (e : (F.app S).IsEquivalence) (a : (F.atLocal S).obj x ⟶ (F.atLocal S).obj y) :
    ∃ b : x ⟶ y, (F.atLocal S).map b = a := by
  let u : frame x ⟶ frame y := (F.app S).preimage a
  refine ⟨(frameHom x y).symm u,?_⟩
  change (F.app S).map (frameHom x y ((frameHom x y).symm u)) = a
  rw [Equiv.apply_symm_apply]
  exact (F.app S).map_preimage a

theorem square_exists (e : (F.app T).IsEquivalence) (u : F.Link x y) (v : F.Link x' y')
    (f : T ⟶ S) (b : y.pull f ⟶ y') :
    ∃ a : x.pull f ⟶ x', F.Square u v f a b := by
  obtain ⟨a,h⟩ := F.local_onto (x:=x.pull f) (y:=x') e
    (inv (eqToHom (F.atLocal_pull f x)) ≫ res f u ≫ base (y:=y) f b ≫ inv v)
  refine ⟨a,?_⟩
  rw [Square,step,h,IsIso.hom_inv_id_assoc,Category.assoc,Category.assoc,IsIso.inv_hom_id,
    Category.comp_id]

def solve (e : (F.app T).IsEquivalence) (u : F.Link x y) (v : F.Link x' y')
    (f : T ⟶ S) (b : y.pull f ⟶ y') : x.pull f ⟶ x' :=
  (F.square_exists e u v f b).choose

theorem solved (e : (F.app T).IsEquivalence) (u : F.Link x y) (v : F.Link x' y')
    (f : T ⟶ S) (b : y.pull f ⟶ y') : F.Square u v f (F.solve e u v f b) b :=
  (F.square_exists e u v f b).choose_spec

theorem post {x y z : Local m r S} (u : F.Link x y) (v : F.Link x z) :
    ∃ b : y ⟶ z, F.Square u v (𝟙 S) (𝟙 x) b := by
  refine ⟨(frameHom y z).symm (inv u ≫ v),?_⟩
  rw [Square,F.step_id,Category.id_comp,res_refl]
  change v = u ≫ 𝟙 (frame y) ≫ frameHom y z ((frameHom y z).symm (inv u ≫ v))
  rw [Category.id_comp,Equiv.apply_symm_apply,IsIso.hom_inv_id_assoc]

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

