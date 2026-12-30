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
public import LeanK6.TensorNorms.SimpleObjects.MarkedClosurePentagon
public import LeanK6.TensorNorms.TensorTrees.Expansion
/-!
The two hexagons use a common positive crossing. The second uses the inverse change of
parenthesization in the given row coordinates.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Closure
open scoped Kronecker
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty copies Copies.product
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] (D : Shape S) (F : Rules S)

def backCoeff (u v w : W S) (x : D.Entry F → K) (e : S)
    (j : WordIx D F ((u.tensor v).tensor w) e) (i : WordIx D F (u.tensor (v.tensor w)) e) : K :=
  let ⟨p,c,⟨a,b,ia,ib,r⟩,ic,s⟩ := j
  emit (fun y : F.Right a b c e => (⟨a,y.1,ia,⟨b,c,ib,ic,y.2.1⟩,y.2.2⟩ :
    WordIx D F (u.tensor (v.tensor w)) e)) (fun y => (D.assoc F x).inv a b c e ⟨p,r,s⟩ y) i

def backward (u v w : W S) : WordRoute (K := K) D F (u.tensor (v.tensor w)) ((u.tensor v).tensor w) where
  coeff x e := Matrix.of (backCoeff D F u v w x e)
  regular e j i := by
    rcases j with ⟨p,c,⟨a,b,ia,ib,r⟩,ic,s⟩
    exact emit_reg _ _ (fun y => reg_entry _) _

def hexRightBlock (a b c : W S) := ((forward (K := K) D F a b c).comp (braid D F a (b.tensor c))).comp
    (forward D F b c a)
def hexRightSteps (a b c : W S) := (((braid (K := K) D F a b).left c).comp (forward D F b a c)).comp
    ((braid D F a c).right b)
def hexLeftBlock (a b c : W S) := ((backward (K := K) D F a b c).comp (braid D F (a.tensor b) c)).comp
    (backward D F c a b)
def hexLeftSteps (a b c : W S) := (((braid (K := K) D F b c).right a).comp (backward D F a c b)).comp
    ((braid D F a c).left b)

variable {D F} {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {P : Setup hb hs L D F} {x : D.Entry F → K}
local notation "X" => W.obj hs L hb
theorem evaluates_backward (h : P.Displays x) (u v w : W S) :
    Evaluates P (backward D F u v w) x (perm K (Equiv.prodAssoc (X u).V (X v).V (X w).V).symm) := by
  let U := u.tensor (v.tensor w)
  let V := (u.tensor v).tensor w
  let M : Matrix (X V).V (X U).V K := perm K (Equiv.prodAssoc (X u).V (X v).V (X w).V).symm
  have hm : M ∈ Maps (X U) (X V) := P.legal (.assocInv (.atom (X u)) (.atom (X v)) (.atom (X w)))
  have row (e : S) (j : WordIx D F V e) : (P.atWord V).p e j * M =
      ∑ i, (backward D F u v w).coeff x e j i • (P.atWord U).p e i := by
    rcases j with ⟨p,c,⟨a,b,ia,ib,r⟩,ic,s⟩
    simp only [backward,Matrix.of_apply,backCoeff,emit_sum]
    exact h.back_all u v w a b c e p ia ib ic r s
  intro e i
  apply (P.atWord V).expand_column P.family e (Maps.comp hm ((P.atWord U).hu e i))
  intro j
  change (P.atWord V).p e j * (M * (P.atWord U).u e i) = _
  rw [← Matrix.mul_assoc,row,Matrix.sum_mul]
  simp only [Matrix.smul_mul,(P.atWord U).dual,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
end LeanK6.Tree.WordRoute
