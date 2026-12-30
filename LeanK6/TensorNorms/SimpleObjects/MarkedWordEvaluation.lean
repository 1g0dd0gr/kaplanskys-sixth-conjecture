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
public import LeanK6.TensorNorms.SimpleObjects.MarkedWordRoutes
/-!
Evaluate structural-edge polynomials on the displayed tree columns. Composition and
tensor contexts preserve the chosen structural coefficients.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity
open scoped Kronecker
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty copies Copies.product
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {D : Shape S} {F : Rules S}
    (P : Setup hb hs L D F) {x : D.Entry F → K}
local notation "X" => W.obj hs L hb

namespace WordRoute
def Evaluates {u v : W S} (W : WordRoute D F (K := K) u v) (x : D.Entry F → K)
    (M : Matrix (X v).V (X u).V K) : Prop :=
  ∀ e (i : WordIx D F u e), M * (P.atWord u).u e i =
    ∑ j, W.coeff x e j i • (P.atWord v).u e j

variable {P}
theorem evaluates_forward (h : P.Displays x) (u v w : W S) :
    Evaluates P (forward D F u v w) x (perm K (Equiv.prodAssoc (X u).V (X v).V (X w).V)) := by
  intro e i
  rcases i with ⟨p,c,⟨a,b,ia,ib,r⟩,ic,s⟩
  simp only [forward,Matrix.of_apply,assocCoeff,emit_sum]
  exact h.forward_all u v w a b c e p ia ib ic r s

theorem evaluates_braid (h : P.Displays x) (u v : W S) :
    Evaluates P (braid D F u v) x (cross (X u).A (X v).R) := by
  intro e i
  rcases i with ⟨a,b,ia,ib,r⟩
  simp only [braid,Matrix.of_apply,braidCoeff,emit_sum]
  exact h.braid_all u v a b e ia ib r

variable {u v w : W S} {A : WordRoute D F (K := K) u v} {B : WordRoute D F (K := K) v w}


theorem Evaluates.comp {morph : Matrix (X v).V (X u).V K} {nextMorph : Matrix (X w).V (X v).V K} (h : Evaluates P A x morph) (h' : Evaluates P B x nextMorph) :
    Evaluates P (A.comp B) x (nextMorph*morph) := by
  intro e i
  rw [Matrix.mul_assoc,h]
  simp only [Matrix.mul_sum,Matrix.mul_smul,h' e,Finset.smul_sum,smul_smul,WordRoute.comp,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem Evaluates.left {morph : Matrix (X v).V (X u).V K} (h : Evaluates P A x morph) (w : W S) :
    Evaluates P (A.left w) x (morph ⊗ₖ (1 : Matrix (X w).V (X w).V K)) := by
  intro e i
  rcases i with ⟨a,c,ia,ic,r⟩
  simp only [WordRoute.left,Matrix.of_apply,leftCoeff,emit_sum,P.join_u]
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,h]
  simp only [kronecker_sum_left,smul_kronecker,Matrix.sum_mul,Matrix.smul_mul]

theorem Evaluates.right {morph : Matrix (X v).V (X u).V K} (h : Evaluates P A x morph) (w : W S) :
    Evaluates P (A.right w) x ((1 : Matrix (X w).V (X w).V K) ⊗ₖ morph) := by
  intro e i
  rcases i with ⟨a,c,ia,ic,r⟩
  simp only [WordRoute.right,Matrix.of_apply,rightCoeff,emit_sum,P.join_u]
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,h]
  simp only [kronecker_sum_right,kronecker_smul,Matrix.sum_mul,Matrix.smul_mul]

theorem Evaluates.eq_coeff {morph : Matrix (X v).V (X u).V K} {B : WordRoute D F (K := K) u v}
    (h : Evaluates P A x morph) (h' : Evaluates P B x morph) (e : S) :
    A.coeff x e = B.coeff x e := by
  ext j i
  have eq := (h e i).symm.trans (h' e i)
  let z := Decomp.point P.family e
  have eq' := congrArg (fun Y => ((P.atWord v).p e j * Y) z z) eq
  simpa only [Matrix.mul_sum,Matrix.mul_smul,(P.atWord v).dual,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using eq'
end WordRoute
end LeanK6.Tree
