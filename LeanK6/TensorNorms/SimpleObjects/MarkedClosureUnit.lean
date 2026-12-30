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
public import LeanK6.TensorNorms.SimpleObjects.MarkedUnitRoutes
/-!
The triangle equation, four inverse equations for the unit constraints and both
associator inverse equations on the marked tuple and its orbit closure.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure
open scoped Kronecker
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty copies Copies.product
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S K H ι : Type} [Field K] [Fintype S] [DecidableEq S] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hi : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {D : Shape S} {F : Rules S}
    {P : Setup hb hi L D F} {x : D.Entry F → K}
local notation "X" => W.obj hi L hb
theorem unitTriangle_on_display (h : P.Displays x) (a b : W S) (e : S) :
    ((forward D F a .unit b).comp ((leftOut D F b).right a)).coeff x e =
      ((rightOut D F a).left b).coeff x e := by
  have l := (evaluates_forward h a .unit b).comp ((eval_leftOut h b).right a)
  have r := (eval_rightOut h a).left b
  have eq : ((1 : Matrix (X a).V (X a).V K) ⊗ₖ perm K (Equiv.punitProd (X b).V)) *
       perm K (Equiv.prodAssoc (X a).V Unit (X b).V) =
       perm K (Equiv.prodPUnit (X a).V) ⊗ₖ (1 : Matrix (X b).V (X b).V K) := by
    rw [permLeft,permRight]
    ext i j
    rw [mul_perm]
    rfl
  exact l.eq_coeff ((congrArg (fun Z => Evaluates P ((rightOut D F a).left b) x Z) eq).mpr r) e

theorem inverse_pair {u v : W S} (A : WordRoute (K := K) D F u v) (B : WordRoute (K := K) D F v u)
    (p : (X u).V ≃ (X v).V) (ha : Evaluates P A x (perm K p))
    (hb : Evaluates P B x (perm K p.symm)) (e : S) :
    (A.comp B).coeff x e = (refl D F u).coeff x e ∧ (B.comp A).coeff x e = (refl D F v).coeff x e := by
  have h₁ := ha.comp hb
  have h₂ := hb.comp ha
  rw [perm_symm] at h₁
  rw [show perm K p * perm K p.symm = 1 from perm_symm K p.symm] at h₂
  exact ⟨h₁.eq_coeff (evaluates_refl P x u) e,h₂.eq_coeff (evaluates_refl P x v) e⟩
end LeanK6.Tree.WordRoute

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Tree LeanK6.Tree.WordRoute
open LeanK6.IntegralTensors.Orbit LeanK6.Closure
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem closure_unitTriangle (a b : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    ((forward T.shape T.rules a .unit b).comp ((leftOut T.shape T.rules b).right a)).coeff y e =
      ((rightOut T.shape T.rules a).left b).coeff y e :=
  T.wordRoutes_closure _ _ (fun g hg => unitTriangle_on_display (T.markedWordGauge_displays g hg) a b) y hy e

local notation "X" => W.obj hs T.L hb
theorem closure_routeInverse {u v : W S}
    (A : WordRoute (K := K) T.shape T.rules u v) (B : WordRoute (K := K) T.shape T.rules v u)
    (p : (X u).V ≃ (X v).V)
    (h : ∀ g (hg : IsGauge T.rules.n g),
      Evaluates (T.markedWordGauge g hg) A (transformed T.rules.n T.shape.src T.shape.tgt T.tuple g) (LeanK6.Power.Half.Double.perm K p) ∧
      Evaluates (T.markedWordGauge g hg) B (transformed T.rules.n T.shape.src T.shape.tgt T.tuple g) (LeanK6.Power.Half.Double.perm K p.symm))
    (y : T.shape.Entry T.rules → K) (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    (A.comp B).coeff y e = 1 ∧ (B.comp A).coeff y e = 1 := by
  have each g (hg : IsGauge T.rules.n g) := inverse_pair A B p (h g hg).1 (h g hg).2
  exact ⟨T.wordRoutes_closure _ (refl _ _ u) (fun g hg l => (each g hg l).1) y hy e,
         T.wordRoutes_closure _ (refl _ _ v) (fun g hg l => (each g hg l).2) y hy e⟩

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty

theorem closure_assoc_inverses (a b c : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    ((forward T.shape T.rules a b c).comp (backward _ _ a b c)).coeff y e = 1 ∧
    ((backward T.shape T.rules a b c).comp (forward _ _ a b c)).coeff y e = 1 := by
  apply T.closure_routeInverse (forward _ _ a b c) (backward _ _ a b c) (Equiv.prodAssoc (X a).V (X b).V (X c).V) _ y hy e
  intro g hg
  have h := T.markedWordGauge_displays g hg
  exact ⟨evaluates_forward h a b c,evaluates_backward h a b c⟩

theorem closure_leftUnit_inverses (a : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    ((leftOut T.shape T.rules a).comp (leftIn _ _ a)).coeff y e = 1 ∧
    ((leftIn T.shape T.rules a).comp (leftOut _ _ a)).coeff y e = 1 := by
  apply T.closure_routeInverse (leftOut _ _ a) (leftIn _ _ a) (Equiv.punitProd (X a).V) _ y hy e
  intro g hg
  have h := T.markedWordGauge_displays g hg
  exact ⟨eval_leftOut h a,eval_leftIn h a⟩

theorem closure_rightUnit_inverses (a : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    ((rightOut T.shape T.rules a).comp (rightIn _ _ a)).coeff y e = 1 ∧
    ((rightIn T.shape T.rules a).comp (rightOut _ _ a)).coeff y e = 1 := by
  apply T.closure_routeInverse (rightOut _ _ a) (rightIn _ _ a) (Equiv.prodPUnit (X a).V) _ y hy e
  intro g hg
  have h := T.markedWordGauge_displays g hg
  exact ⟨eval_rightOut h a,eval_rightIn h a⟩
end LeanK6.Simple.Data
