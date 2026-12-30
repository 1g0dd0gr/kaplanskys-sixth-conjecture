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

public import LeanK6.TensorNorms.FiniteSubsets.Witness
public import LeanK6.Divisibility.TensorProducts.CoverSum
public import LeanK6.InvariantTensors.FusionRules.Triple
public import LeanK6.TensorNorms.SimpleObjects.Dual

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

def Elementary {S : Type} : W S → Prop
  | .atom _ | .unit => True
  | .tensor u v => Elementary u ∧ Elementary v
  | .dual u => Elementary u
  | .sum _ => False

abbrev Plain (S : Type) := {w : W S // Elementary w}

def times {S : Type} (u v : Plain S) : Plain S :=
  ⟨u.val.tensor v.val,u.property,v.property⟩

def dualOf {S : Type} (u : Plain S) : Plain S := ⟨u.val.dual,u.property⟩

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p

structure Blocks (u : W S) where
  I : Type
  [ft : Fintype I]
  [de : DecidableEq I]
  part : I → Plain S
  inc : ∀ i, Matrix (T.X u).V (T.X (part i).val).V k
  proj : ∀ i, Matrix (T.X (part i).val).V (T.X u).V k
  hi : ∀ i, inc i ∈ Maps (T.X (part i).val) (T.X u)
  hp : ∀ i, proj i ∈ Maps (T.X u) (T.X (part i).val)
  same : ∀ i, proj i * inc i = 1
  off : ∀ i j, i ≠ j → proj i * inc j = 0
  total : ∑ i, inc i * proj i = 1

attribute [instance] Blocks.ft Blocks.de

def single (u : W S) (hu : Elementary u) : Blocks T u where
  I := Unit
  part _ := ⟨u,hu⟩
  inc _ := 1
  proj _ := 1
  hi _ := Maps.ident _
  hp _ := Maps.ident _
  same _ := Matrix.one_mul _
  off i j h := (h (Subsingleton.elim _ _)).elim
  total := by simp

namespace Blocks
variable {T} {u v w z : W S} (D : Blocks T u) (E : Blocks T v)

def dual : Blocks T u.dual where
  I := D.I
  part i := dualOf (D.part i)
  inc i := (D.proj i)ᵀ
  proj i := (D.inc i)ᵀ
  hi i := transpose_maps b hb hs (D.hp i)
  hp i := transpose_maps b hb hs (D.hi i)
  same i := by rw [← Matrix.transpose_mul,D.same,Matrix.transpose_one]
  off i j h := by rw [← Matrix.transpose_mul,D.off _ _ h.symm,Matrix.transpose_zero]
  total := by simp only [← Matrix.transpose_mul,← Matrix.transpose_sum,D.total,Matrix.transpose_one]

def tensor : Blocks T (u.tensor v) where
  I := D.I × E.I
  part x := times (D.part x.1) (E.part x.2)
  inc x := D.inc x.1 ⊗ₖ E.inc x.2
  proj x := D.proj x.1 ⊗ₖ E.proj x.2
  hi x := Maps.tensor b hb (D.hi x.1) (E.hi x.2)
  hp x := Maps.tensor b hb (D.hp x.1) (E.hp x.2)
  same x := by
    change (D.proj x.1 ⊗ₖ E.proj x.2) * (D.inc x.1 ⊗ₖ E.inc x.2) = 1
    rw [← mul_kronecker_mul,D.same,E.same,one_kronecker_one]
  off i j h := by
    change (D.proj i.1 ⊗ₖ E.proj i.2) * (D.inc j.1 ⊗ₖ E.inc j.2) = 0
    rw [← mul_kronecker_mul]
    by_cases e : i.1 = j.1
    · rw [E.off _ _ (fun q => h (Prod.ext e q)),kronecker_zero]
    · rw [D.off _ _ e,zero_kronecker]
  total := by
    change ∑ x : D.I × E.I, (D.inc x.1 ⊗ₖ E.inc x.2) * (D.proj x.1 ⊗ₖ E.proj x.2) = 1
    calc
      _ = (∑ i, D.inc i * D.proj i) ⊗ₖ (∑ j, E.inc j * E.proj j) := by
        simp only [Fusion.kronecker_sum_left,Fusion.kronecker_sum_right,Fintype.sum_prod_type,
          mul_kronecker_mul]
        exact Finset.sum_comm
      _ = 1 := by rw [D.total,E.total,one_kronecker_one]

end Blocks

def direct {n : ℕ} (u : Fin n → W S) (D : ∀ i, Blocks T (u i)) : Blocks T (.sum u) where
  I := Σ i, (D i).I
  part x := (D x.1).part x.2
  inc x := insertCell (fun i => T.X (u i)) x.1 * (D x.1).inc x.2
  proj x := (D x.1).proj x.2 * removeCell (fun i => T.X (u i)) x.1
  hi x := Maps.comp (insert_maps (fun i => T.X (u i)) x.1) ((D x.1).hi x.2)
  hp x := Maps.comp ((D x.1).hp x.2) (remove_maps (fun i => T.X (u i)) x.1)
  same x := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell _ _),Site.cell_same,
      Matrix.one_mul,(D x.1).same]
  off := by
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    dsimp only
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell _ _)]
    by_cases e : j = i
    · subst j
      rw [Site.cell_same,Matrix.one_mul,(D i).off a c (by intro q; subst c; exact h rfl)]
    · rw [Site.cell_diff _ _ _ e,Matrix.zero_mul,Matrix.mul_zero]
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (cells_total (fun i => T.X (u i)))
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    have e := congrArg (fun M => insertCell (fun i => T.X (u i)) i * M *
      removeCell (fun i => T.X (u i)) i) (D i).total
    simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_one,Matrix.mul_assoc] using e

def blocks : (u : W S) → Blocks T u
  | .atom a => single T (.atom a) trivial
  | .unit => single T .unit trivial
  | .tensor u v => (blocks u).tensor (blocks v)
  | .dual u => (blocks u).dual
  | .sum u => direct T u fun i => blocks (u i)

end LeanK6.Divisibility.SimpleWords
