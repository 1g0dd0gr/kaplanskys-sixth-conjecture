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

public import LeanK6.TensorNorms.TensorTrees.Contraction
public import LeanK6.TensorNorms.TensorTrees.Nest
public import LeanK6.TensorNorms.TensorTrees.Pairing

/-! # The dual of a tensor product under the same specialization -/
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


theorem cup_inner (u v : W S) :
    R.Rel v (u.dual.tensor (u.tensor v)) (fun _ => innerCup k (X u).V (X v).V)
      (innerCup K (Y u).V (Y v).V) := by
  have h₁ := ((R.cup u).tensor (R.ident v)).comp (R.lunitInv v)
  exact (R.assoc u.dual u v).comp h₁

theorem cap_inner (u v : W S) :
    R.Rel (u.tensor (u.dual.tensor v)) v (fun _ => innerCap k (X u).V (X v).V)
      (innerCap K (Y u).V (Y v).V) := by
  have h₁ := ((R.cap u).tensor (R.ident v)).comp (R.assocInv u u.dual v)
  exact (R.lunit v).comp h₁

theorem cup_pair (u v : W S) :
    R.Rel .unit ((v.dual.tensor u.dual).tensor (u.tensor v))
      (fun _ => nestedCup k (X u).V (X v).V) (nestedCup K (Y u).V (Y v).V) := by
  have h₁ := ((R.ident v.dual).tensor (R.cup_inner u v)).comp (R.cup v)
  exact (R.assocInv v.dual u.dual (u.tensor v)).comp h₁

theorem cap_pair (u v : W S) :
    R.Rel ((v.tensor u).tensor (u.dual.tensor v.dual)) .unit
      (fun _ => nestedCap k (X u).V (X v).V) (nestedCap K (Y u).V (Y v).V) := by
  have h₁ := ((R.ident v).tensor (R.cap_inner u v.dual)).comp (R.assoc v u (u.dual.tensor v.dual))
  exact (R.cap v).comp h₁

theorem reverse (u v : W S) :
    R.Rel ((u.tensor v).dual) (v.dual.tensor u.dual)
      (fun _ => perm k (Equiv.prodComm (X u).V (X v).V))
      (perm K (Equiv.prodComm (Y u).V (Y v).V)) := by
  have h := R.contract (u := v.dual.tensor u.dual) (v := u.tensor v) (w := (u.tensor v).dual)
    (R.cup_pair u v) (R.cap (u.tensor v))
  exact h.congr (fun _ => slide_reverse k (X u).V (X v).V) (slide_reverse K (Y u).V (Y v).V)

theorem reverseInv (u v : W S) :
    R.Rel (v.dual.tensor u.dual) ((u.tensor v).dual)
      (fun _ => perm k (Equiv.prodComm (X u).V (X v).V).symm)
      (perm K (Equiv.prodComm (Y u).V (Y v).V).symm) := by
  have h := R.contract (u := (u.tensor v).dual) (v := u.tensor v) (w := v.dual.tensor u.dual)
    (R.cup (u.tensor v)) (R.cap_pair v u)
  exact h.congr (fun _ => slide_reverse_inv k (X u).V (X v).V)
    (slide_reverse_inv K (Y u).V (Y v).V)

end Bridge
end LeanK6.Tree
