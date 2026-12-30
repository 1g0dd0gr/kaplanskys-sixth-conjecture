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
public import LeanK6.TensorNorms.SimpleObjects.MarkedHexagonRoutes
public import LeanK6.TensorNorms.TensorTrees.Unit
/-! Both directions of each marked unit constraint, in the same word bases. -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Closure
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty copies Copies.product Copies.singleton
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] (D : Shape S) (F : Rules S)
def refl (w : W S) : WordRoute (K := K) D F w w where
  coeff _ _ := 1
  regular _ := reg_matrix _

def leftIn (u : W S) : WordRoute (K := K) D F u ((.unit : W S).tensor u) where
  coeff x e := Matrix.of fun j idx => emit
    (fun i => (⟨D.unit,e,⟨rfl⟩,idx,i⟩ : WordIx D F ((.unit : W S).tensor u) e))
    (fun i => D.inclusion F x (.left e) i) j
  regular e j idx := emit_reg _ (fun x i => D.inclusion F x (.left e) i) (fun _ => reg_entry _) j

def leftOut (u : W S) : WordRoute (K := K) D F ((.unit : W S).tensor u) u where
  coeff x e := Matrix.of fun idx j => emit
    (fun i => (⟨D.unit,e,⟨rfl⟩,idx,i⟩ : WordIx D F ((.unit : W S).tensor u) e))
    (fun i => D.projection F x (.left e) i) j
  regular e idx j := emit_reg _ (fun x i => D.projection F x (.left e) i) (fun _ => reg_entry _) j

def rightIn (u : W S) : WordRoute (K := K) D F u (u.tensor .unit) where
  coeff x e := Matrix.of fun j idx => emit
    (fun i => (⟨e,D.unit,idx,⟨rfl⟩,i⟩ : WordIx D F (u.tensor .unit) e))
    (fun i => D.inclusion F x (.right e) i) j
  regular e j idx := emit_reg _ (fun x i => D.inclusion F x (.right e) i) (fun _ => reg_entry _) j

def rightOut (u : W S) : WordRoute (K := K) D F (u.tensor .unit) u where
  coeff x e := Matrix.of fun idx j => emit
    (fun i => (⟨e,D.unit,idx,⟨rfl⟩,i⟩ : WordIx D F (u.tensor .unit) e))
    (fun i => D.projection F x (.right e) i) j
  regular e idx j := emit_reg _ (fun x i => D.projection F x (.right e) i) (fun _ => reg_entry _) j

variable {D F} {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {P : Setup hb hs L D F} {x : D.Entry F → K}
local notation "X" => W.obj hs L hb
theorem evaluates_refl (P : Setup hb hs L D F) (x : D.Entry F → K) (w : W S) :
    Evaluates P (refl D F w) x (1 : Matrix (X w).V (X w).V K) := by
  intro e i
  simp [refl,Matrix.one_apply,ite_smul]

theorem evaluates_from_rows {u v : W S} (Z : WordRoute (K := K) D F u v)
    (M : Matrix (X v).V (X u).V K) (hm : M ∈ Maps (X u) (X v))
    (hr : ∀ e (j : WordIx D F v e), (P.atWord v).p e j * M =
        ∑ i, Z.coeff x e j i • (P.atWord u).p e i) : Evaluates P Z x M := by
  intro e i
  apply (P.atWord v).expand_column P.family e (Maps.comp hm ((P.atWord u).hu e i))
  intro j
  rw [← Matrix.mul_assoc,hr,Matrix.sum_mul]
  simp only [Matrix.smul_mul,(P.atWord u).dual,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem eval_leftIn (h : P.Displays x) (u : W S) :
    Evaluates P (leftIn D F u) x (perm K (Equiv.punitProd (X u).V).symm) := by
  intro e j
  simp only [leftIn,Matrix.of_apply,emit_sum]
  exact h.left_all u e j

theorem eval_leftOut (h : P.Displays x) (u : W S) :
    Evaluates P (leftOut D F u) x (perm K (Equiv.punitProd (X u).V)) := by
  apply evaluates_from_rows _ _ (P.legal (.lunit (.atom (X u))))
  intro e j
  simp only [leftOut,Matrix.of_apply,emit_sum]
  exact h.leftOut_all u e j

theorem eval_rightIn (h : P.Displays x) (u : W S) :
    Evaluates P (rightIn D F u) x (perm K (Equiv.prodPUnit (X u).V).symm) := by
  intro e j
  simp only [rightIn,Matrix.of_apply,emit_sum]
  exact h.right_all u e j

theorem eval_rightOut (h : P.Displays x) (u : W S) :
    Evaluates P (rightOut D F u) x (perm K (Equiv.prodPUnit (X u).V)) := by
  apply evaluates_from_rows _ _ (P.legal (.runit (.atom (X u))))
  intro e j
  simp only [rightOut,Matrix.of_apply,emit_sum]
  exact h.rightOut_all u e j
end LeanK6.Tree.WordRoute
