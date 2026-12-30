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
public import LeanK6.TensorNorms.SimpleObjects.MarkedCategoryFusion
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

@[expose] public section
noncomputable section

namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Closure
open scoped Kronecker

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] (D : Shape S) (F : Rules S)

def twist (u : W S) : WordRoute (K := K) D F u u :=
  zag (cup D F u) ((braid D F u u.dual).comp (capLeft D F u))

def twistAt (x : D.Entry F → K) (u : W S) : WordRoute (K := K) D F u u where
  coeff _ := (twist D F u).coeff x
  regular _ := reg_matrix _

variable {D F} {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {L : S → Letter.{0} t (read b)} {P : Setup hb hs L D F} {x : D.Entry F → K}

local notation "X" => W.obj hs L hb

def twistMatrix {A : Type} [Fintype A] [DecidableEq A] (R : Matrix (A × A) (A × A) K) :
    Matrix A A K :=
  perm K (Equiv.punitProd A) *
    (((Duality.cap K A * R) ⊗ₖ (1 : Matrix A A K)) *
      (perm K (Equiv.prodAssoc A A A).symm *
        (((1 : Matrix A A K) ⊗ₖ Duality.cup K A) * perm K (Equiv.prodPUnit A).symm)))

theorem eval_twist (h : P.Displays x) (u : W S) :
    Evaluates P (twist D F u) x (twistMatrix (A := (X u).V) (cross (X u).A (X u.dual).R)) :=
  ((((eval_rightIn h u).comp ((eval_cup h u).right u)).comp
    (evaluates_backward h u u.dual u)).comp
    (((evaluates_braid h u u.dual).comp (eval_capLeft h u)).left u)).comp (eval_leftOut h u)

end LeanK6.Tree.WordRoute

namespace LeanK6.Structure.Shape.WordCategory
open LeanK6.Rigidity LeanK6.Tree LeanK6.Exhaust
open CategoryTheory MonoidalCategory

section Duality
variable {𝒞 : Type} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] {X Y : 𝒞}

def twistIso (P : ExactPairing X Y) (Q : ExactPairing Y X) : X ≅ X :=
  let : ExactPairing X Y := P
  rightDualIso (BraidedCategory.exactPairing_swap X Y) Q

theorem twistIso_hom (P : ExactPairing X Y) (Q : ExactPairing Y X) :
    (twistIso P Q).hom =
      ((((ρ_ X).inv ≫ X ◁ Q.coevaluation') ≫ (α_ X Y X).inv) ≫
        ((β_ X Y).hom ≫ P.evaluation') ▷ X) ≫ (λ_ X).hom := by
  change (ρ_ X).inv ≫ X ◁ Q.coevaluation' ≫ X ◁ 𝟙 Y ▷ X ≫ (α_ X Y X).inv ≫
    ((β_ X Y).hom ≫ P.evaluation') ▷ X ≫ (λ_ X).hom = _
  simp only [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.assoc]

end Duality

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {x y : D.Entry F → K} {h : D.Coherent F y}

def twist (X : WordCategory h) : X ≅ X :=
  twistIso (HasRightDual.exact (X := X)) (HasLeftDual.exact (Y := X))

theorem twist_blocks (X : WordCategory h) :
    block X.twist.hom = (WordRoute.twist D F X.word).coeff y := by
  rw [twist,twistIso_hom]
  rfl

theorem twist_scalar (h : D.Coherent F y) (a : S) :
    ∃ z : Kˣ, (atom h a).twist.hom = (z : K) • 𝟙 _ := by
  let X := atom h a
  obtain ⟨z,hz⟩ := (simples h).scalar a X.twist.hom
  change X.twist.hom = z • 𝟙 X at hz
  have hn : z ≠ 0 := by
    intro he
    apply (simples h).nonzero a
    change 𝟙 X = 0
    rw [← X.twist.hom_inv_id,hz,he,zero_smul,Limits.zero_comp]
  exact ⟨Units.mk0 z hn,hz⟩

end LeanK6.Structure.Shape.WordCategory

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Tree LeanK6.Tree.WordRoute
open LeanK6.IntegralTensors.Orbit LeanK6.Closure

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem twist_gauge (a : S) (g : GaugeIndex T.rules.n → K) (hg : IsGauge T.rules.n g) (e : S) :
    (twist T.shape T.rules (.atom a)).coeff
      (transformed T.rules.n T.shape.src T.shape.tgt T.tuple g) e =
    (twist T.shape T.rules (.atom a)).coeff T.tuple e := by
  have h := eval_twist (T.markedWordGauge_displays g hg) (.atom a)
  apply h.eq_coeff (B := twistAt T.shape T.rules T.tuple (.atom a))
  have hi := eval_twist (T.markedWordGauge_displays _ (identity_ok T.rules.n (K := K))) (.atom a)
  rw [transformed_id] at hi
  intro c i
  exact hi c i

theorem closure_twist (a : S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) :
    (twist T.shape T.rules (.atom a)).coeff y =
    (twist T.shape T.rules (.atom a)).coeff T.tuple :=
  funext <| T.wordRoutes_closure (twist T.shape T.rules (.atom a))
    (twistAt T.shape T.rules T.tuple (.atom a)) (T.twist_gauge a) y hy

end LeanK6.Simple.Data

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Tree
open LeanK6.IntegralTensors.Orbit LeanK6.Closure
open LeanK6.Structure.Shape.WordCategory CategoryTheory

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem original_onClosure : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple T.tuple := by
  intro P h
  have hh := h _ (identity_ok T.rules.n (K := K))
  rwa [transformed_id] at hh

theorem closure_twist_scalar (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (a : S) :
    ∃ z : Kˣ, (atom (T.closure_coherent T.tuple T.original_onClosure) a).twist.hom = (z : K) • 𝟙 _ ∧
      (atom (T.closure_coherent y hy) a).twist.hom = (z : K) • 𝟙 _ := by
  let Y := atom (T.closure_coherent y hy) a
  let X := atom (T.closure_coherent T.tuple T.original_onClosure) a
  obtain ⟨z,hz⟩ := twist_scalar (T.closure_coherent T.tuple T.original_onClosure) a
  refine ⟨z,hz,?_⟩
  exact ((twist_blocks Y).trans (T.closure_twist a y hy)).trans ((twist_blocks X).symm.trans hz)

end LeanK6.Simple.Data
end
