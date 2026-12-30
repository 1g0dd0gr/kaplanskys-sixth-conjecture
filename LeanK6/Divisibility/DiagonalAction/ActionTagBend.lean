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
public import LeanK6.Divisibility.DiagonalAction.ActionContraction
public import LeanK6.Divisibility.DiagonalObject.Bend

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open LeanK6.TraceBounds.Stage LeanK6.Ultra LeanK6.PartialTrace
open scoped Kronecker TensorProduct Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5600

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
    {a : Basis ι (Local p) H} {ha : Fits a t}
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (P Q : Tag a ha)

theorem bendInput_act :
    toAct a ha (bendInput (word P) (word Q)).ρ = (P.bent hs Q).act := by
  change toAct a ha (Rep.pair
    (Rep.pair (dualRep (General.rep a ha P.act)).ρ (General.rep a ha P.act).ρ)
    (Rep.pair (General.rep a ha Q.act).ρ (dualRep (General.rep a ha Q.act)).ρ)) = _
  rw [toAct_pair,toAct_pair,toAct_pair,dual_act,dual_act,General.rep_act,General.rep_act]
  rfl

def wordBend (R : Matrix Unit (P.bent hs Q).V (Local p))
    (hR : R ∈ arrows (P.bent hs Q).act (Tag.unit a ha).act) :
    word P ⊗ word Q ⟶ word P ⊗ word Q :=
  bendMap hs (word P) (word Q) (RepCat.ofMat R (by
    apply (mem_arrows a ha _ _ _).mp
    rw [bendInput_act hs,unit_act]
    exact hR))

theorem wordBend_mat (R : Matrix Unit (P.bent hs Q).V (Local p))
    (hR : R ∈ arrows (P.bent hs Q).act (Tag.unit a ha).act) :
    RepCat.mat (wordBend hs P Q R hR) =
      Matrix.of fun r c : P.V × Q.V => R () ((r.1,c.1),(c.2,r.2)) := by
  rw [wordBend,bendMap_mat,RepCat.mat_ofMat]
  rfl

theorem wordBend_bound {M : Forgotten a ha} (hM : M.Ribbon hs)
    (R : Matrix Unit (P.bent hs Q).V (Local p))
    (hR : Bound M (P.bent hs Q) (Tag.unit a ha) R 0) :
    Bound M (P.prod Q) (P.prod Q) (RepCat.mat (wordBend hs P Q R hR.good)) 0 := by
  rw [wordBend_mat]
  exact Bend.all hs hM P Q R hR

end LeanK6.Divisibility.DiagonalAction
end
