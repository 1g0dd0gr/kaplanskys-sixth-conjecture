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

public import LeanK6.TensorNorms.TensorTrees.Assoc
public import LeanK6.TensorNorms.TensorTrees.Tests

/-! # Transport of the two changes of parenthesization -/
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



theorem assoc (w v u : W S) : R.Rel ((w.tensor v).tensor u) (w.tensor (v.tensor u))
    (fun _ => perm k (Equiv.prodAssoc (X w).V (X v).V (X u).V))
    (perm K (Equiv.prodAssoc (Y w).V (Y v).V (Y u).V)) := by
  refine ⟨fun n => (R.stage n).legal (.assoc (.atom (X w)) (.atom (X v)) (.atom (X u))),
    R.limit.legal (.assoc (.atom (Y w)) (.atom (Y v)) (.atom (Y u))),?_⟩
  rintro e h ⟨f,d,⟨a,c₀,i,j,r⟩,l,s⟩
  exact R.column (u := (w.tensor v).tensor u) (v := w.tensor (v.tensor u)) (a := e)
    (i := h) (j := ⟨f,d,⟨a,c₀,i,j,r⟩,l,s⟩)
    (f := fun _ => perm k (Equiv.prodAssoc (X w).V (X v).V (X u).V))
    (g := perm K (Equiv.prodAssoc (Y w).V (Y v).V (Y u).V)) (I := F.Right a c₀ d e)
    (s := fun n y => (D.assoc F (R.x n)).m a c₀ d e y ⟨f,r,s⟩)
    (t' := fun y => (D.assoc F R.y).m a c₀ d e y ⟨f,r,s⟩)
    (fun y => ⟨a,y.1,i,⟨c₀,d,j,l,y.2.1⟩,y.2.2⟩)
    (fun y => R.converges ⟨.assoc a c₀ d e f y.1 false,
      two F.n (c₀,d,y.1) (a,y.1,e) y.2,two F.n (a,c₀,f) (f,d,e) (r,s)⟩)
    (fun n => (R.finite n).forward_all w v u a c₀ d e f i j l r s)
    (R.infinite.forward_all w v u a c₀ d e f i j l r s)

theorem assocInv (w v u : W S) : R.Rel (w.tensor (v.tensor u)) ((w.tensor v).tensor u)
    (fun _ => perm k (Equiv.prodAssoc (X w).V (X v).V (X u).V).symm)
    (perm K (Equiv.prodAssoc (Y w).V (Y v).V (Y u).V).symm) := by
  refine ⟨fun n => (R.stage n).legal (.assocInv (.atom (X w)) (.atom (X v)) (.atom (X u))),
    R.limit.legal (.assocInv (.atom (Y w)) (.atom (Y v)) (.atom (Y u))),?_⟩
  rintro e ⟨f,d,⟨a,c₀,i,j,r⟩,l,s⟩ h
  exact R.row (u := w.tensor (v.tensor u)) (v := (w.tensor v).tensor u) (a := e)
    (i := ⟨f,d,⟨a,c₀,i,j,r⟩,l,s⟩) (j := h)
    (f := fun _ => perm k (Equiv.prodAssoc (X w).V (X v).V (X u).V).symm)
    (g := perm K (Equiv.prodAssoc (Y w).V (Y v).V (Y u).V).symm) (I := F.Right a c₀ d e)
    (s := fun n y => (D.assoc F (R.x n)).inv a c₀ d e ⟨f,r,s⟩ y)
    (t' := fun y => (D.assoc F R.y).inv a c₀ d e ⟨f,r,s⟩ y)
    (fun y => ⟨a,y.1,i,⟨c₀,d,j,l,y.2.1⟩,y.2.2⟩)
    (fun y => R.converges ⟨.assoc a c₀ d e f y.1 true,
      two F.n (a,c₀,f) (f,d,e) (r,s),two F.n (c₀,d,y.1) (a,y.1,e) y.2⟩)
    (fun n => (R.finite n).back_all w v u a c₀ d e f i j l r s)
    (R.infinite.back_all w v u a c₀ d e f i j l r s)


end Bridge
end LeanK6.Tree
