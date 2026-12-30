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
public import LeanK6.TensorNorms.SimpleObjects.MarkedWordGauges
public import LeanK6.InvariantTensors.StructureConstants.Polynomial
/-!
The labelled-tree coefficient matrices of the two paths of the pentagon. Edges use the
forward associator and braiding entries of the marked tuple.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Rigidity LeanK6.Structure LeanK6.Exhaust LeanK6.Closure Matrix
attribute [local implicit_reducible] copies Copies.product
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] (D : Shape S) (F : Rules S)
abbrev WordIx (w : W S) (a : S) := (copies D F w).I a
structure WordRoute (u v : W S) where
  coeff : (D.Entry F → K) → ∀ a, Matrix (WordIx D F v a) (WordIx D F u a) K
  regular : ∀ a, RegularMat fun x => coeff x a

namespace WordRoute
variable {D F}
def emit {J O : Type} [Fintype J] [DecidableEq O] (f : J → O) (c : J → K) (o : O) : K :=
  ∑ j, if f j = o then c j else 0

theorem emit_reg {I J O : Type} [Fintype J] [DecidableEq O] (f : J → O)
    (c : (I → K) → J → K) (hc : ∀ j, Regular fun x => c x j) (o : O) :
    Regular fun x => emit f (c x) o := by
  refine reg_sum fun j => ?_
  by_cases h : f j = o
  · simpa only [if_pos h] using hc j
  · simpa only [if_neg h] using (reg_const (I := I) (0 : K))

theorem emit_sum {J O E : Type} [Fintype J] [Fintype O] [DecidableEq O]
    [AddCommMonoid E] [Module K E] (f : J → O) (c : J → K) (v : O → E) :
    ∑ o, emit f c o • v o = ∑ j, c j • v (f j) := by
  simp only [emit,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable (D F)
def assocCoeff (u v w : W S) (x : D.Entry F → K) (e : S)
    (j : WordIx D F (u.tensor (v.tensor w)) e)
    (i : WordIx D F ((u.tensor v).tensor w) e) : K :=
  let ⟨p,c,⟨a,b,ia,ib,r⟩,ic,s⟩ := i
  emit (fun y : F.Right a b c e => (⟨a,y.1,ia,⟨b,c,ib,ic,y.2.1⟩,y.2.2⟩ :
    WordIx D F (u.tensor (v.tensor w)) e)) (fun y => (D.assoc F x).m a b c e y ⟨p,r,s⟩) j

def forward (u v w : W S) : WordRoute (K := K) D F ((u.tensor v).tensor w) (u.tensor (v.tensor w)) where
  coeff x e := Matrix.of (assocCoeff D F u v w x e)
  regular e j i := by
    rcases i with ⟨p,c,⟨a,b,ia,ib,r⟩,ic,s⟩
    exact emit_reg _ _ (fun y => reg_entry _) _

def braidCoeff (u v : W S) (x : D.Entry F → K) (e : S)
    (j : WordIx D F (v.tensor u) e) (i : WordIx D F (u.tensor v) e) : K :=
  let ⟨a,b,ia,ib,l⟩ := i
  emit (fun r : Fin (F.n (b,a,e)) => (⟨b,a,ib,ia,r⟩ : WordIx D F (v.tensor u) e))
    (fun r => D.crossing F x a b e r l) j

def braid (u v : W S) : WordRoute (K := K) D F (u.tensor v) (v.tensor u) where
  coeff x e := Matrix.of (braidCoeff D F u v x e)
  regular e j i := by
    rcases i with ⟨a,b,ia,ib,r⟩
    change Regular fun x : D.Entry F → K => emit (fun l : Fin (F.n (b,a,e)) =>
      (⟨b,a,ib,ia,l⟩ : WordIx D F (v.tensor u) e)) (fun l => D.crossing F x a b e l r) j
    exact emit_reg _ (fun x l => D.crossing F x a b e l r) (fun l => reg_entry _) j

variable {D F} {u v w : W S}
def comp (P : WordRoute (K := K) D F u v) (Q : WordRoute (K := K) D F v w) : WordRoute (K := K) D F u w where
  coeff x a := Q.coeff x a * P.coeff x a
  regular a := (Q.regular a).mul (P.regular a)

def leftCoeff (P : WordRoute (K := K) D F u v) (w : W S) (x : D.Entry F → K) (e : S)
    (j : WordIx D F (v.tensor w) e) (i : WordIx D F (u.tensor w) e) : K :=
  let ⟨a,b,ia,ib,r⟩ := i
  emit (fun l : WordIx D F v a => (⟨a,b,l,ib,r⟩ : WordIx D F (v.tensor w) e))
    (fun l => P.coeff x a l ia) j

def left (P : WordRoute (K := K) D F u v) (w : W S) : WordRoute (K := K) D F (u.tensor w) (v.tensor w) where
  coeff x e := Matrix.of (leftCoeff P w x e)
  regular e j i := by
    rcases i with ⟨a,b,ia,ib,r⟩
    exact emit_reg _ _ (fun l => P.regular a l ia) _

def rightCoeff (w : W S) (P : WordRoute (K := K) D F u v) (x : D.Entry F → K) (e : S)
    (j : WordIx D F (w.tensor v) e) (i : WordIx D F (w.tensor u) e) : K :=
  let ⟨a,b,ia,ib,r⟩ := i
  emit (fun l : WordIx D F v b => (⟨a,b,ia,l,r⟩ : WordIx D F (w.tensor v) e))
    (fun l => P.coeff x b l ib) j

def right (P : WordRoute (K := K) D F u v) (w : W S) : WordRoute (K := K) D F (w.tensor u) (w.tensor v) where
  coeff x e := Matrix.of (rightCoeff w P x e)
  regular e j i := by
    rcases i with ⟨a,b,ia,ib,r⟩
    exact emit_reg _ _ (fun l => P.regular b l ib) _

variable (D F)
def pentagonShort (a b c d : W S) := (forward (K := K) D F (a.tensor b) c d).comp (forward D F a b (c.tensor d))
def pentagonLong (a b c d : W S) := (((forward (K := K) D F a b c).left d).comp
  (forward D F a (b.tensor c) d)).comp ((forward D F b c d).right a)

end WordRoute
end LeanK6.Tree
