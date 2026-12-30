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

public import LeanK6.TensorNorms.TensorTrees.Unit
public import LeanK6.TensorNorms.TensorTrees.Tests

/-! # The unit constraints in both directions in tree coordinates -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J)))
    (L : S → Letter.{0} t (read b)) (L' : S → Letter.{0} t (read c))
    (D : Shape S) (F : Rules S)
local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc



theorem lunitInv (u : W S) : R.Rel (u) ((.unit : W S).tensor u)
    (fun _ => perm k (Equiv.punitProd (X u).V).symm) (perm K (Equiv.punitProd (Y u).V).symm) := by
  refine ⟨fun n => (R.stage n).legal (.lunitInv (.atom (X u))),
    R.limit.legal (.lunitInv (.atom (Y u))),?_⟩
  intro a h j
  exact R.column (u := u) (v := (.unit : W S).tensor u) (a := a)
    (i := h) (j := j)
    (f := fun _ => perm k (Equiv.punitProd (X u).V).symm) (g := perm K (Equiv.punitProd (Y u).V).symm)
    (s := fun n i => D.inclusion F (R.x n) (.left a) i)
    (t' := fun i => D.inclusion F R.y (.left a) i)
    (fun i => ⟨D.unit,a,⟨rfl⟩,j,i⟩)
    (fun i => R.converges ⟨.marked (.left a) false,LeanK6.Structure.single F.n (D.unit,a,a) i,Shape.emptyIndex F⟩)
    (fun n => (R.finite n).left_all u a j) (R.infinite.left_all u a j)

theorem lunit (u : W S) : R.Rel ((.unit : W S).tensor u) (u)
    (fun _ => perm k (Equiv.punitProd (X u).V)) (perm K (Equiv.punitProd (Y u).V)) := by
  refine ⟨fun n => (R.stage n).legal (.lunit (.atom (X u))),
    R.limit.legal (.lunit (.atom (Y u))),?_⟩
  intro a j h
  exact R.row (u := (.unit : W S).tensor u) (v := u) (a := a)
    (i := j) (j := h)
    (f := fun _ => perm k (Equiv.punitProd (X u).V)) (g := perm K (Equiv.punitProd (Y u).V))
    (s := fun n i => D.projection F (R.x n) (.left a) i)
    (t' := fun i => D.projection F R.y (.left a) i)
    (fun i => ⟨D.unit,a,⟨rfl⟩,j,i⟩)
    (fun i => R.converges ⟨.marked (.left a) true,Shape.emptyIndex F,LeanK6.Structure.single F.n (D.unit,a,a) i⟩)
    (fun n => (R.finite n).leftOut_all u a j) (R.infinite.leftOut_all u a j)

theorem runitInv (u : W S) : R.Rel (u) (u.tensor .unit)
    (fun _ => perm k (Equiv.prodPUnit (X u).V).symm) (perm K (Equiv.prodPUnit (Y u).V).symm) := by
  refine ⟨fun n => (R.stage n).legal (.runitInv (.atom (X u))),
    R.limit.legal (.runitInv (.atom (Y u))),?_⟩
  intro a h j
  exact R.column (u := u) (v := u.tensor .unit) (a := a)
    (i := h) (j := j)
    (f := fun _ => perm k (Equiv.prodPUnit (X u).V).symm) (g := perm K (Equiv.prodPUnit (Y u).V).symm)
    (s := fun n i => D.inclusion F (R.x n) (.right a) i)
    (t' := fun i => D.inclusion F R.y (.right a) i)
    (fun i => ⟨a,D.unit,j,⟨rfl⟩,i⟩)
    (fun i => R.converges ⟨.marked (.right a) false,LeanK6.Structure.single F.n (a,D.unit,a) i,Shape.emptyIndex F⟩)
    (fun n => (R.finite n).right_all u a j) (R.infinite.right_all u a j)

theorem runit (u : W S) : R.Rel (u.tensor .unit) (u)
    (fun _ => perm k (Equiv.prodPUnit (X u).V)) (perm K (Equiv.prodPUnit (Y u).V)) := by
  refine ⟨fun n => (R.stage n).legal (.runit (.atom (X u))),
    R.limit.legal (.runit (.atom (Y u))),?_⟩
  intro a j h
  exact R.row (u := u.tensor .unit) (v := u) (a := a)
    (i := j) (j := h)
    (f := fun _ => perm k (Equiv.prodPUnit (X u).V)) (g := perm K (Equiv.prodPUnit (Y u).V))
    (s := fun n i => D.projection F (R.x n) (.right a) i)
    (t' := fun i => D.projection F R.y (.right a) i)
    (fun i => ⟨a,D.unit,j,⟨rfl⟩,i⟩)
    (fun i => R.converges ⟨.marked (.right a) true,Shape.emptyIndex F,LeanK6.Structure.single F.n (a,D.unit,a) i⟩)
    (fun n => (R.finite n).rightOut_all u a j) (R.infinite.rightOut_all u a j)


end Bridge
end LeanK6.Tree
