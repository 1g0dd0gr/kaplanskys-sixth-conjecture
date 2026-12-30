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

public import LeanK6.TensorNorms.FusionNorms.Central
public import LeanK6.TensorNorms.TensorWords.StructuralMorphisms
public import LeanK6.TensorNorms.FusionNorms.Rep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Structural morphisms between duals of words

The isomorphisms (X ⊗ Y)^* ≅ Y^* ⊗ X^*, X ≅ X^{**} and 1^* ≅ 1 are composites of evaluations,
coevaluations, associators and unitors. So if these are integral, or are morphisms of K, then so
are the former.
-/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.Power.Half.Double.Fus
open LeanK6.Flag.TensorSlots
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

section Matrices
variable {L A B U : Type} [Field L] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype U] [DecidableEq U]

/-- From A ⊗ U → B to A → B ⊗ U^*. -/
def turn (h : Matrix B (A × U) L) : Matrix (B × U) A L := Matrix.of fun p a => h p.1 (a,p.2)

theorem perm_left {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (M : Matrix X Z L) (i : Y) (j : Z) : (perm L e * M) i j = M (e.symm i) j :=
  LeanK6.IntegralTensors.RegularMeridian.Rep.shift_mul M e i j

theorem perm_right {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (M : Matrix Z Y L) (e : X ≃ Y) (i : Z) (j : X) : (M * perm L e) i j = M i (e j) :=
  LeanK6.IntegralTensors.RegularMeridian.Rep.mul_shift M e i j

theorem turn_eq (h : Matrix B (A × U) L) :
    (h ⊗ₖ (1 : Matrix U U L)) * (perm L (Equiv.prodAssoc A U U).symm *
      (((1 : Matrix A A L) ⊗ₖ Duality.cup L U) * perm L (Equiv.prodPUnit A).symm)) = turn h := by
  ext ⟨i,u⟩ a
  rw [Matrix.mul_apply]
  simp only [perm_left,perm_right]
  simp [turn,Fintype.sum_prod_type,Matrix.one_apply,Duality.cup,Duality.cap]

/-- The entries of (V^* ⊗ U^*) ⊗ (U ⊗ V) → 1. -/
theorem nested (i : A) (j : B) (k : B) (l : A) :
    (Duality.cap L B * (((1 : Matrix B B L) ⊗ₖ perm L (Equiv.punitProd B)) *
      (((1 : Matrix B B L) ⊗ₖ (Duality.cap L A ⊗ₖ (1 : Matrix B B L))) *
        (((1 : Matrix B B L) ⊗ₖ perm L (Equiv.prodAssoc A A B).symm) *
          perm L (Equiv.prodAssoc B A (A × B)))))) () ((k,l),(i,j)) =
      perm L (Equiv.prodComm A B).symm (i,j) (k,l) := by
  have e : (1 : Matrix B B L) = perm L (Equiv.refl B) := (RepCat.shift_refl B).symm
  rw [show ((1 : Matrix B B L) ⊗ₖ perm L (Equiv.prodAssoc A A B).symm) =
      perm L (Equiv.prodCongr (Equiv.refl B) (Equiv.prodAssoc A A B).symm) by
        rw [e]; exact RepCat.shift_kron _ _,
    show ((1 : Matrix B B L) ⊗ₖ perm L (Equiv.punitProd B)) =
      perm L (Equiv.prodCongr (Equiv.refl B) (Equiv.punitProd B)) by
        rw [e]; exact RepCat.shift_kron _ _]
  simp only [← Matrix.mul_assoc]
  rw [perm_right,perm_right,Matrix.mul_apply]
  simp only [perm_right]
  change _ = if ((i,j) : A × B) = (l,k) then 1 else 0
  by_cases h1 : i = l <;> by_cases h2 : j = k <;>
    simp [Fintype.sum_prod_type,Matrix.one_apply,Duality.cap,h1,h2,Ne.symm,eq_comm]
end Matrices

variable {L H ι : Type} [Field L] [Ring H] [HopfAlgebra L H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι L H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (Letter.{0} t (read b))}

/-- A class of maps between words which is closed under composition and tensor product and
contains the identities, associators, unitors, evaluations and coevaluations. -/
structure Calculus (hs : Function.Involutive (HopfAlgebra.antipode L (A := H)))
    (P : ∀ {U V : Letter.{0} t (read b)}, Form b hb Λ U → Form b hb Λ V →
      Matrix V.V U.V L → Prop) : Prop where
  comp : ∀ {U V W} {u : Form b hb Λ U} {v : Form b hb Λ V} {w : Form b hb Λ W}
    {g : Matrix W.V V.V L} {f : Matrix V.V U.V L}, P v w g → P u v f → P u w (g * f)
  tensor : ∀ {U V W Z} {u : Form b hb Λ U} {v : Form b hb Λ V} {w : Form b hb Λ W}
    {z : Form b hb Λ Z} {f : Matrix V.V U.V L} {g : Matrix Z.V W.V L},
    P u v f → P w z g → P (u.tensor w) (v.tensor z) (f ⊗ₖ g)
  ident : ∀ {U} (u : Form b hb Λ U), P u u 1
  assoc : ∀ {U V W} (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W),
    P ((u.tensor v).tensor w) (u.tensor (v.tensor w)) (perm L (Equiv.prodAssoc U.V V.V W.V)) ∧
    P (u.tensor (v.tensor w)) ((u.tensor v).tensor w) (perm L (Equiv.prodAssoc U.V V.V W.V).symm)
  lunit : ∀ {U} (u : Form b hb Λ U),
    P (.tensor .unit u) u (perm L (Equiv.punitProd U.V)) ∧
    P u (.tensor .unit u) (perm L (Equiv.punitProd U.V).symm)
  runit : ∀ {U} (u : Form b hb Λ U),
    P (u.tensor .unit) u (perm L (Equiv.prodPUnit U.V)) ∧
    P u (u.tensor .unit) (perm L (Equiv.prodPUnit U.V).symm)
  cup : ∀ {U} (u : Form b hb Λ U), P .unit ((u.dual hs).tensor u) (Duality.cup L U.V)
  cupLeft : ∀ {U} (u : Form b hb Λ U), P .unit (u.tensor (u.dual hs)) (Duality.cup L U.V)
  capLeft : ∀ {U} (u : Form b hb Λ U), P ((u.dual hs).tensor u) .unit (Duality.cap L U.V)
  cap : ∀ {U} (u : Form b hb Λ U), P (u.tensor (u.dual hs)) .unit (Duality.cap L U.V)

namespace Calculus
variable {hs : Function.Involutive (HopfAlgebra.antipode L (A := H))}
  {P : ∀ {U V : Letter.{0} t (read b)}, Form b hb Λ U → Form b hb Λ V → Matrix V.V U.V L → Prop}
  (C : Calculus hs P) {A B U V : Letter.{0} t (read b)} (a : Form b hb Λ A) (v : Form b hb Λ B)
  (u : Form b hb Λ U) (w : Form b hb Λ V)
include C

theorem turn {h : Matrix B.V (A.V × U.V) L} (hh : P (a.tensor u) v h) :
    P a (v.tensor (u.dual hs)) (Fusion.turn h) := by
  rw [← turn_eq h]
  exact C.comp (C.tensor hh (C.ident _)) (C.comp (C.assoc _ _ _).2
    (C.comp (C.tensor (C.ident _) (C.cupLeft u)) (C.runit _).2))

theorem turn' {h : Matrix B.V (A.V × U.V) L} (hh : P (a.tensor (u.dual hs)) v h) :
    P a (v.tensor u) (Fusion.turn h) := by
  rw [← turn_eq h]
  exact C.comp (C.tensor hh (C.ident _)) (C.comp (C.assoc _ _ _).2
    (C.comp (C.tensor (C.ident _) (C.cup u)) (C.runit _).2))

theorem adj {h : Matrix Unit (A.V × U.V) L} (hh : P (a.tensor u) .unit h) :
    P a (u.dual hs) (Matrix.of fun (i : U.V) j => h () (j,i)) := by
  have e := C.comp (C.lunit _).1 (C.turn a .unit u hh)
  refine cast (congrArg (P a (u.dual hs)) ?_) e
  ext i j
  exact perm_left _ _ i j

theorem adj' {h : Matrix Unit (A.V × U.V) L} (hh : P (a.tensor (u.dual hs)) .unit h) :
    P a u (Matrix.of fun (i : U.V) j => h () (j,i)) := by
  have e := C.comp (C.lunit _).1 (C.turn' a .unit u hh)
  refine cast (congrArg (P a u) ?_) e
  ext i j
  exact perm_left _ _ i j

theorem dunit : P (.dual hs .unit) .unit (1 : Matrix Unit Unit L) ∧
    P .unit (.dual hs .unit) (1 : Matrix Unit Unit L) := by
  constructor
  · refine cast (congrArg (P (.dual hs .unit) .unit) ?_)
      (C.comp (C.capLeft .unit) (C.runit (.dual hs .unit)).2)
    ext i j
    exact perm_right _ _ i j
  · refine cast (congrArg (P .unit (.dual hs .unit)) ?_) (C.adj .unit .unit (C.lunit .unit).1)
    ext i j
    rfl

theorem pivot : P u ((u.dual hs).dual hs) (1 : Matrix U.V U.V L) ∧
    P ((u.dual hs).dual hs) u (1 : Matrix U.V U.V L) := by
  constructor
  · refine cast (congrArg (P u ((u.dual hs).dual hs)) ?_) (C.adj u (u.dual hs) (C.cap u))
    ext i j
    simp [Duality.cap,Matrix.one_apply,eq_comm]
  · refine cast (congrArg (P ((u.dual hs).dual hs) u) ?_)
      (C.adj' ((u.dual hs).dual hs) u (C.capLeft (u.dual hs)))
    ext i j
    simp [Duality.cap,Matrix.one_apply,eq_comm]

theorem reverse : P ((u.tensor w).dual hs) ((w.dual hs).tensor (u.dual hs))
      (perm L (Equiv.prodComm U.V V.V)) ∧
    P ((w.dual hs).tensor (u.dual hs)) ((u.tensor w).dual hs)
      (perm L (Equiv.prodComm U.V V.V).symm) := by
  constructor
  · have h := C.comp (C.capLeft (u.tensor w)) (C.assoc ((u.tensor w).dual hs) u w).1
    refine cast (congrArg (P ((u.tensor w).dual hs) ((w.dual hs).tensor (u.dual hs))) ?_)
      (C.turn _ _ u (C.adj _ w h))
    ext ⟨i,j⟩ ⟨k,l⟩
    change (Duality.cap L (U.V × V.V) * perm L (Equiv.prodAssoc (U.V × V.V) U.V V.V)) ()
      (((k,l),j),i) = _
    rw [perm_right]
    change (1 : Matrix (U.V × V.V) (U.V × V.V) L) (k,l) (j,i) =
      if ((i,j) : V.V × U.V) = (l,k) then 1 else 0
    rw [Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    constructor <;> intro e <;> cases e <;> rfl
  · have h := C.comp (C.capLeft w) (C.comp (C.tensor (C.ident (w.dual hs)) (C.lunit w).1)
      (C.comp (C.tensor (C.ident (w.dual hs)) (C.tensor (C.capLeft u) (C.ident w)))
        (C.comp (C.tensor (C.ident (w.dual hs)) (C.assoc (u.dual hs) u w).2)
          (C.assoc (w.dual hs) (u.dual hs) (u.tensor w)).1)))
    refine cast (congrArg (P ((w.dual hs).tensor (u.dual hs)) ((u.tensor w).dual hs)) ?_)
      (C.adj _ (u.tensor w) h)
    ext ⟨i,j⟩ ⟨k,l⟩
    exact nested i j k l
end Calculus

/-- The structural maps are morphisms of Rep D(H). -/
theorem maps_calculus (hs : Function.Involutive (HopfAlgebra.antipode L (A := H))) :
    Calculus (b := b) (hb := hb) (Λ := Λ) hs (fun {U V} _ _ f => f ∈ Maps U V) := by
  have h : LeanK6.Simple.Legal b hb hs := LeanK6.AllWords.legal b hb hs
  exact {
    comp := fun hg hf => Maps.comp hg hf
    tensor := fun hf hg => Maps.tensor b hb hf hg
    ident := fun _ => Maps.ident _
    assoc := fun {U V W} _ _ _ => ⟨h (.assoc (.atom U) (.atom V) (.atom W)),
      h (.assocInv (.atom U) (.atom V) (.atom W))⟩
    lunit := fun {U} _ => ⟨h (.lunit (.atom U)),h (.lunitInv (.atom U))⟩
    runit := fun {U} _ => ⟨h (.runit (.atom U)),h (.runitInv (.atom U))⟩
    cup := fun {U} _ => h (.cup (.atom U))
    cupLeft := fun {U} _ => h (.cupLeft (.atom U))
    capLeft := fun {U} _ => h (.capLeft (.atom U))
    cap := fun {U} _ => h (.cap (.atom U)) }
end LeanK6.Statements.Fusion
