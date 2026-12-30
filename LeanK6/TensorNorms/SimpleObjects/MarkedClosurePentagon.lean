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
public import LeanK6.TensorNorms.SimpleObjects.MarkedWordEvaluation
/-!
The two polynomial paths around the four-factor pentagon agree at every point of the
marked orbit closure.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure
open scoped Kronecker
variable {K A B C : Type} [Field K]
theorem permRight [DecidableEq B] [DecidableEq C] (e : A ≃ B) :
    perm K e ⊗ₖ (1 : Matrix C C K) = perm K (e.prodCongr (Equiv.refl C)) := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  simp only [Matrix.kronecker_apply,perm,Matrix.of_apply,Equiv.prodCongr_apply,Matrix.one_apply]
  split <;> split <;> simp_all

theorem permLeft [DecidableEq A] [DecidableEq C] (e : B ≃ C) :
    (1 : Matrix A A K) ⊗ₖ perm K e = perm K ((Equiv.refl A).prodCongr e) := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  simp only [Matrix.kronecker_apply,perm,Matrix.of_apply,Equiv.prodCongr_apply,Matrix.one_apply]
  split <;> split <;> simp_all

theorem physicalPentagon (k A B C D : Type) [Field k] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] :
    perm k (Equiv.prodAssoc A B (C × D)) * perm k (Equiv.prodAssoc (A × B) C D) =
    ((1 : Matrix A A k) ⊗ₖ perm k (Equiv.prodAssoc B C D)) *
      (perm k (Equiv.prodAssoc A (B × C) D) *
      (perm k (Equiv.prodAssoc A B C) ⊗ₖ (1 : Matrix D D k))) := by
  rw [permLeft,permRight]
  ext i j
  rw [mul_perm,perm_mul,mul_perm]
  rcases i with ⟨a,b,c,d⟩
  rcases j with ⟨⟨⟨a',b'⟩,c'⟩,d'⟩
  simp [perm,and_assoc]

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty copies Copies.product
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {D : Shape S} {F : Rules S}
    {P : Setup hb hs L D F} {x : D.Entry F → K}
local notation "X" => W.obj hs L hb

theorem pentagon_on_display (h : P.Displays x) (a b c d : W S) (e : S) :
    (pentagonShort D F a b c d).coeff x e = (pentagonLong D F a b c d).coeff x e := by
  have short := (evaluates_forward h (a.tensor b) c d).comp (evaluates_forward h a b (c.tensor d))
  have long := (((evaluates_forward h a b c).left d).comp (evaluates_forward h a (b.tensor c) d)).comp
    ((evaluates_forward h b c d).right a)
  have eq := physicalPentagon K (X a).V (X b).V (X c).V (X d).V
  exact short.eq_coeff ((congrArg (fun Z => Evaluates P (pentagonLong D F a b c d) x Z) eq).mpr long) e

end LeanK6.Tree.WordRoute
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Tree LeanK6.Tree.WordRoute
open LeanK6.IntegralTensors.Orbit LeanK6.Closure
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem wordRoutes_closure {u v : W S} (A B : WordRoute (K := K) T.shape T.rules u v)
    (h : ∀ g, IsGauge T.rules.n g → ∀ e, A.coeff (transformed T.rules.n T.shape.src T.shape.tgt T.tuple g) e =
      B.coeff (transformed T.rules.n T.shape.src T.shape.tgt T.tuple g) e)
    (y : T.shape.Entry T.rules → K) (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    A.coeff y e = B.coeff y e := by
  ext j i
  obtain ⟨p,hp⟩ := A.regular e j i
  obtain ⟨q,hq⟩ := B.regular e j i
  have hz := hy (p-q) (fun g hg => by
    rw [map_sub,hp,hq]
    exact sub_eq_zero.mpr (congrArg (fun M => M j i) (h g hg e)))
  simpa only [map_sub,hp,hq,sub_eq_zero] using hz

theorem closure_pentagon (a b c d : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    (pentagonShort T.shape T.rules a b c d).coeff y e = (pentagonLong T.shape T.rules a b c d).coeff y e :=
  T.wordRoutes_closure _ _ (fun g hg => pentagon_on_display (T.markedWordGauge_displays g hg) a b c d) y hy e
end LeanK6.Simple.Data
