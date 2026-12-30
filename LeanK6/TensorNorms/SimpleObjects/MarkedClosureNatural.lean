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
public import LeanK6.TensorNorms.SimpleObjects.MarkedClosureTriangles
public import LeanK6.TensorNorms.SimpleObjects.MarkedClosureHexagon

@[expose] public section
noncomputable section
namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Closure
open scoped Kronecker

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {u v w U V W' s t' : W S}

def tensor (R : WordRoute (K := K) D F u v) (Q : WordRoute (K := K) D F U V) :
    WordRoute (K := K) D F (u.tensor U) (v.tensor V) :=
  (R.left U).comp (Q.right v)

variable {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {L : S → Letter.{0} t (read b)} {P : Setup hb hs L D F} {x : D.Entry F → K}

local notation "X" => W.obj hs L hb

theorem realize (P : Setup hb hs L D F) (R : WordRoute (K := K) D F u v) (x : D.Entry F → K) :
    ∃ f : Maps (X u) (X v), Evaluates P R x f.val := by
  let B := P.basis u v
  let c : (copies D F u).Index (copies D F v) → K :=
    fun i => R.coeff x i.1 i.2.1 i.2.2
  let f := B.equivFun.symm c
  refine ⟨f,evaluates_from_parts R f.val f.property ?_⟩
  intro e j i
  rw [(P.atWord u).part_scalar (P.atWord v) P.family f]
  exact congrArg (fun a : K => a • (1 : Matrix (L e).V (L e).V K))
    (congrFun (B.equivFun.apply_symm_apply c) ⟨e,j,i⟩)

theorem Evaluates.equal {A B : WordRoute (K := K) D F u v} {f g : Matrix (X v).V (X u).V K}
    (h : Evaluates P A x f) (k : Evaluates P B x g) (he : f = g) (e : S) :
    A.coeff x e = B.coeff x e := by
  subst g
  exact h.eq_coeff k e

theorem Evaluates.tensor {A : WordRoute (K := K) D F u v} {B : WordRoute (K := K) D F U V}
    {f : Matrix (X v).V (X u).V K} {g : Matrix (X V).V (X U).V K}
    (h : Evaluates P A x f) (k : Evaluates P B x g) :
    Evaluates P (A.tensor B) x (f ⊗ₖ g) := by
  have z := (h.left U).comp (k.right v)
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at z
  exact z

theorem left_refl_on_display (P : Setup hb hs L D F) (x : D.Entry F → K) (u v : W S) (e : S) :
    ((refl D F u).left v).coeff x e = (refl D F (u.tensor v)).coeff x e :=
  ((evaluates_refl P x u).left v).equal (evaluates_refl P x (u.tensor v)) Matrix.one_kronecker_one e

theorem right_refl_on_display (P : Setup hb hs L D F) (x : D.Entry F → K) (u v : W S) (e : S) :
    ((refl D F v).right u).coeff x e = (refl D F (u.tensor v)).coeff x e :=
  ((evaluates_refl P x v).right u).equal (evaluates_refl P x (u.tensor v)) Matrix.one_kronecker_one e

theorem tensor_comp_on_display (P : Setup hb hs L D F) (x : D.Entry F → K)
    (A : WordRoute (K := K) D F u v) (B : WordRoute (K := K) D F U V)
    (C : WordRoute (K := K) D F v w) (E : WordRoute (K := K) D F V W') :
    ∀ e, ((A.tensor B).comp (C.tensor E)).coeff x e =
      ((A.comp C).tensor (B.comp E)).coeff x e := by
  obtain ⟨_,ha⟩ := realize P A x
  obtain ⟨_,hb⟩ := realize P B x
  obtain ⟨_,hc⟩ := realize P C x
  obtain ⟨_,he⟩ := realize P E x
  exact ((ha.tensor hb).comp (hc.tensor he)).equal ((ha.comp hc).tensor (hb.comp he))
    (Matrix.mul_kronecker_mul _ _ _ _).symm

theorem assoc_natural_on_display (h : P.Displays x)
    (A : WordRoute (K := K) D F u v) (B : WordRoute (K := K) D F U V)
    (C : WordRoute (K := K) D F s t') :
    ∀ e, (((A.tensor B).tensor C).comp (forward D F v V t')).coeff x e =
      ((forward D F u U s).comp (A.tensor (B.tensor C))).coeff x e := by
  obtain ⟨_,ha⟩ := realize P A x
  obtain ⟨_,hb⟩ := realize P B x
  obtain ⟨_,hc⟩ := realize P C x
  refine (((ha.tensor hb).tensor hc).comp (evaluates_forward h v V t')).equal
    ((evaluates_forward h u U s).comp (ha.tensor (hb.tensor hc))) ?_
  ext ⟨i,j,k⟩ ⟨⟨a,b⟩,c⟩
  rw [perm_mul_entry,mul_perm_entry]
  simp [mul_assoc]
  rfl

theorem left_natural_on_display (h : P.Displays x) (A : WordRoute (K := K) D F u v) :
    ∀ e, ((A.right .unit).comp (leftOut D F v)).coeff x e = ((leftOut D F u).comp A).coeff x e := by
  obtain ⟨_,ha⟩ := realize P A x
  refine ((ha.right .unit).comp (eval_leftOut h v)).equal ((eval_leftOut h u).comp ha) ?_
  ext i ⟨a,j⟩
  rw [perm_mul_entry,mul_perm_entry]
  simp [Matrix.one_apply]
  rfl

theorem right_natural_on_display (h : P.Displays x) (A : WordRoute (K := K) D F u v) :
    ∀ e, ((A.left .unit).comp (rightOut D F v)).coeff x e = ((rightOut D F u).comp A).coeff x e := by
  obtain ⟨_,ha⟩ := realize P A x
  refine ((ha.left .unit).comp (eval_rightOut h v)).equal ((eval_rightOut h u).comp ha) ?_
  ext i ⟨j,a⟩
  rw [perm_mul_entry,mul_perm_entry]
  simp [Matrix.one_apply]
  rfl

theorem braid_natural_right_on_display (h : P.Displays x) (w : W S) (A : WordRoute (K := K) D F u v) :
    ∀ e, ((A.right w).comp (braid D F w v)).coeff x e =
      ((braid D F w u).comp (A.left w)).coeff x e := by
  obtain ⟨f,hf⟩ := realize P A x
  exact ((hf.right w).comp (evaluates_braid h w v)).equal ((evaluates_braid h w u).comp (hf.left w))
    (natural_second (X w).A (R := (X u).R) (R' := (X v).R) f.val f.property.1).symm

theorem braid_natural_left_on_display (h : P.Displays x) (A : WordRoute (K := K) D F u v) (w : W S) :
    ∀ e, ((A.left w).comp (braid D F v w)).coeff x e =
      ((braid D F u w).comp (A.right w)).coeff x e := by
  obtain ⟨f,hf⟩ := realize P A x
  exact ((hf.left w).comp (evaluates_braid h v w)).equal ((evaluates_braid h u w).comp (hf.right w))
    (natural_two (A := (X u).A) (A' := (X v).A) (R := (X w).R) (R' := (X w).R)
      f.val 1 f.property.2 (fun _ => by rw [Matrix.one_mul,Matrix.mul_one])).symm

end LeanK6.Tree.WordRoute

namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Exhaust

variable {S K : Type} [Fintype S] [DecidableEq S] [Field K]

structure Natural (D : Shape S) (F : Rules S) (y : D.Entry F → K) : Prop where
  left_refl : ∀ u v e, ((refl D F u).left v).coeff y e = 1
  right_refl : ∀ u v e, ((refl D F v).right u).coeff y e = 1
  tensor_comp : ∀ {u v w U V W'} (A : WordRoute (K := K) D F u v) (B : WordRoute (K := K) D F U V)
    (C : WordRoute (K := K) D F v w) (E : WordRoute (K := K) D F V W') e,
    ((A.tensor B).comp (C.tensor E)).coeff y e = ((A.comp C).tensor (B.comp E)).coeff y e
  assoc : ∀ {u v U V s t} (A : WordRoute (K := K) D F u v) (B : WordRoute (K := K) D F U V)
    (C : WordRoute (K := K) D F s t) e,
    (((A.tensor B).tensor C).comp (forward D F v V t)).coeff y e =
      ((forward D F u U s).comp (A.tensor (B.tensor C))).coeff y e
  left : ∀ {u v} (A : WordRoute (K := K) D F u v) e,
    ((A.right .unit).comp (leftOut D F v)).coeff y e = ((leftOut D F u).comp A).coeff y e
  right : ∀ {u v} (A : WordRoute (K := K) D F u v) e,
    ((A.left .unit).comp (rightOut D F v)).coeff y e = ((rightOut D F u).comp A).coeff y e
  braid_right : ∀ {u v} w (A : WordRoute (K := K) D F u v) e,
    ((A.right w).comp (braid D F w v)).coeff y e = ((braid D F w u).comp (A.left w)).coeff y e
  braid_left : ∀ {u v} (A : WordRoute (K := K) D F u v) w e,
    ((A.left w).comp (braid D F v w)).coeff y e = ((braid D F u w).comp (A.right w)).coeff y e

end LeanK6.Structure.Shape

namespace LeanK6.Simple.Data

open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Closure

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem closure_natural (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) :
    T.shape.Natural T.rules y where
  left_refl u v := T.wordRoutes_closure _ (refl _ _ (u.tensor v))
    (fun g hg => left_refl_on_display (T.markedWordGauge g hg) _ u v) y hy
  right_refl u v := T.wordRoutes_closure _ (refl _ _ (u.tensor v))
    (fun g hg => right_refl_on_display (T.markedWordGauge g hg) _ u v) y hy
  tensor_comp A B C E := T.wordRoutes_closure _ _
    (fun g hg => tensor_comp_on_display (T.markedWordGauge g hg) _ A B C E) y hy
  assoc A B C := T.wordRoutes_closure _ _
    (fun g hg => assoc_natural_on_display (T.markedWordGauge_displays g hg) A B C) y hy
  left A := T.wordRoutes_closure _ _
    (fun g hg => left_natural_on_display (T.markedWordGauge_displays g hg) A) y hy
  right A := T.wordRoutes_closure _ _
    (fun g hg => right_natural_on_display (T.markedWordGauge_displays g hg) A) y hy
  braid_right w A := T.wordRoutes_closure _ _
    (fun g hg => braid_natural_right_on_display (T.markedWordGauge_displays g hg) w A) y hy
  braid_left A w := T.wordRoutes_closure _ _
    (fun g hg => braid_natural_left_on_display (T.markedWordGauge_displays g hg) A w) y hy

end LeanK6.Simple.Data
end
