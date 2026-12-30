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

public import LeanK6.TensorNorms.Filtrations.Letter
public import LeanK6.TensorNorms.Filtrations.Action

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module
open scoped TensorProduct Kronecker
namespace LeanK6.Power.Half.Double.Index
open LeanK6.GroundField
variable {ι κ K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [Fintype κ]
    {t : Table ι} {t' : Table κ} {b : Basis ι K H}
    (hb : Fits b t) (e : ι ≃ κ) (hb' : Fits (b.reindex e) t')

theorem sum_index {X : Type*} [AddCommMonoid X] (f : ι → X) :
    (∑ j, f (e.symm j)) = ∑ i, f i := e.symm.sum_comp f

include hb hb' in
omit [Fintype ι] [Fintype κ] in
theorem unit_index (j : κ) :
    (t'.unitCoeff j : K) = (t.unitCoeff (e.symm j) : K) := by
  rw [← hb'.1,← hb.1]
  simp only [Basis.coord_apply,Basis.repr_reindex,Finsupp.equivMapDomain_apply]

include hb hb' in
omit [Fintype ι] [Fintype κ] in
theorem mul_index (i j k : κ) :
    (t'.mulCoeff i j k : K) = (t.mulCoeff (e.symm i) (e.symm j) (e.symm k) : K) := by
  rw [← hb'.2,← hb.2]
  simp only [Basis.coord_apply,Basis.repr_reindex,Finsupp.equivMapDomain_apply,Basis.reindex_apply]

omit [Fintype ι] [Fintype κ] in
theorem basis_pair :
    (b.reindex e).tensorProduct (b.reindex e) = (b.tensorProduct b).reindex (e.prodCongr e) := by
  ext ⟨i,j⟩
  simp [Basis.tensorProduct_apply']

omit [Fintype ι] [Fintype κ] in
theorem comul_index (i j k : κ) :
    comul (read (b.reindex e)) i j k = comul (read b) (e.symm i) (e.symm j) (e.symm k) := by
  change ((b.reindex e).tensorProduct (b.reindex e)).coord (j,k)
    (Coalgebra.comul ((b.reindex e) i)) = _
  rw [basis_pair e]
  simp only [Basis.coord_apply,Basis.repr_reindex,Finsupp.equivMapDomain_apply,Basis.reindex_apply]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem counit_index (i : κ) : counit (read (b.reindex e)) i = counit (read b) (e.symm i) := by
  change Coalgebra.counit ((b.reindex e) i) = Coalgebra.counit (b (e.symm i))
  rw [Basis.reindex_apply]

omit [Fintype ι] [Fintype κ] in
theorem anti_index (i j : κ) : antipode (read (b.reindex e)) i j = antipode (read b) (e.symm i) (e.symm j) := by
  change (b.reindex e).coord j (HopfAlgebra.antipode K ((b.reindex e) i)) = _
  simp only [Basis.coord_apply,Basis.repr_reindex,Finsupp.equivMapDomain_apply,Basis.reindex_apply]
  rfl

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

include hb hb' in
def action (A : Action t K V) : Action t' K V where
  mat j := A.mat (e.symm j)
  unit := by
    simp only [unit_index hb e hb']
    exact (sum_index e (fun i => (t.unitCoeff i : K) • A.mat i)).trans A.unit
  mul i j := by
    rw [A.mul]
    simp only [mul_index hb e hb']
    exact (sum_index e (fun k => (t.mulCoeff (e.symm i) (e.symm j) k : K) • A.mat k)).symm

def coaction (A : Coaction (read b) V) : Coaction (read (b.reindex e)) V where
  mat j := A.mat (e.symm j)
  counital := by
    simp only [counit_index e]
    exact (sum_index e (fun i => counit (read b) i • A.mat i)).trans A.counital
  coassoc i j := by
    rw [A.coassoc]
    simp only [comul_index e]
    exact (sum_index e (fun k => comul (read b) k (e.symm i) (e.symm j) • A.mat k)).symm

theorem sum_index3 {M : Type*} [AddCommMonoid M] (F : ι → ι → ι → M) :
    (∑ i, ∑ j, ∑ k, F (e.symm i) (e.symm j) (e.symm k)) =
    ∑ i, ∑ j, ∑ k, F i j k := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
    (sum_index e (fun i => ∑ j, ∑ k, F i j k))
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_))
    (sum_index e (fun j => ∑ k, F (e.symm i) j k))
  exact sum_index e (F (e.symm i) (e.symm j))

theorem compatible {A : Action t K V} {B : Coaction (read b) V} (h : CompatibleActionCoaction A B) :
    CompatibleActionCoaction (action hb e hb' A) (coaction e B) := by
  intro x y
  simp only [action,coaction,comul_index e,mul_index hb e hb']
  have h1 := sum_index3 e (fun a r g =>
    (comul (read b) (e.symm x) a r * (t.mulCoeff g r (e.symm y) : K)) • (B.mat g * A.mat a))
  have h2 := sum_index3 e (fun a r g =>
    (comul (read b) (e.symm x) a r * (t.mulCoeff a g (e.symm y) : K)) • (A.mat r * B.mat g))
  exact h1.trans ((h _ _).trans h2.symm)

def letter (U : Letter.{0} t (read b)) : Letter.{0} t' (read (b.reindex e)) where
  V := U.V
  R := action hb e hb' U.R
  A := coaction e U.A
  compatible := compatible hb e hb' U.compatible

@[simp] theorem mat_R (U : Letter.{0} t (read b)) (i : κ) :
    (letter hb e hb' U).R.mat i = U.R.mat (e.symm i) := rfl
@[simp] theorem mat_A (U : Letter.{0} t (read b)) (i : κ) :
    (letter hb e hb' U).A.mat i = U.A.mat (e.symm i) := rfl

theorem cross_index (A : Coaction (read b) V) (B : Action t K W) :
    cross (coaction e A) (action hb e hb' B) = cross A B := by
  apply Matrix.ext
  intro r c
  exact sum_index e (fun j => A.mat j r.2 c.1 * B.mat j r.1 c.2)


end LeanK6.Power.Half.Double.Index
