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
public import LeanK6.TensorNorms.FusionCategories.DirectSums
public import LeanK6.TensorNorms.SimpleObjects.Concrete
public import LeanK6.TensorNorms.FusionCategories.RegularDouble
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

namespace LeanK6.Divisibility.General
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Statements.Fusion
open scoped Kronecker

section Letters
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

structure Symbol (t : Table ι) (x : Slot ι → K) where
  letter : Letter.{0} t x
  factors : Option (Spelling K × Spelling K)

variable {S : Type} [Fintype S] {A : S → Letter.{0} t (read b)}

def labels (A : S → Letter.{0} t (read b)) : Fus.Labels S (Center (RepCat K H)) where
  Index := Symbol t (read b)
  obj u := center b hb hs u.letter
  simple i := ⟨A i,none⟩

def simples (hA : Simple.Family A) : Simples K (Center (RepCat K H)) S where
  obj := labels b hb hs A
  nonzero i := by
    let e : Simple.Iso (img b hb (F K H) (labels b hb hs A i)) (A i) := centerIso b hb hs _
    intro h
    have k := congrArg (val e e) h
    rw [val_id,val_zero] at k
    obtain ⟨v⟩ := hA.pos i
    exact one_ne_zero (by simpa using congrFun (congrFun k v) v : (1 : K) = 0)
  scalar i f := by
    let e : Simple.Iso (img b hb (F K H) (labels b hb hs A i)) (A i) := centerIso b hb hs _
    obtain ⟨a,ha⟩ := hA.schur i _ (val_maps e e f)
    refine ⟨a,val_ext e e ?_⟩
    rw [ha,← val_id e]
    exact (map_smul (valLin e e) a (𝟙 _)).symm
  distinct i j h f := by
    let e (i) : Simple.Iso (img b hb (F K H) (labels b hb hs A i)) (A i) := centerIso b hb hs _
    apply val_ext (e i) (e j)
    rw [val_zero]
    exact hA.off i j h _ (val_maps _ _ f)
  split X := by
    let e (i) : Simple.Iso (img b hb (F K H) (labels b hb hs A i)) (A i) := centerIso b hb hs _
    let u := Simple.Iso.refl (img b hb (F K H) X)
    obtain ⟨P⟩ := hA.split (img b hb (F K H) X)
    refine ⟨P.n,fun i a => fromMat (e i) u ⟨_,P.hu i a⟩,
      fun i a => fromMat u (e i) ⟨_,P.hp i a⟩,val_ext u u ?_⟩
    rw [val_sum,val_id]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) P.complete
    rw [val_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [val_comp _ (e i),val_fromMat,val_fromMat]

end Letters
section Dominance
open LeanK6.Ultra LeanK6.TraceBounds.Stage
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  (b : Basis ι (Local p) H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {n : ℕ} {d : Fin n → ℕ} (e : H ≃ₐ[Local p] SplitAlg (Local p) d)

include hb hs e in
theorem dominant : Dominant (F (Local p) H) := by
  intro Y
  obtain ⟨W,q,j,hq,hj,h⟩ := RegularDouble.cover b hb e (toAct b hb Y.ρ)
  let X := center b hb hs W.obj
  have hi : j ∈ arrows (toAct b hb Y.ρ) (toAct b hb (rep b hb W.act).ρ) := by
    rw [rep_act]
    exact hj
  have hr : q ∈ arrows (toAct b hb (rep b hb W.act).ρ) (toAct b hb Y.ρ) := by
    rw [rep_act]
    exact hq
  let i : Y ⟶ X.1 := RepCat.ofMat j ((mem_arrows b hb _ _ j).mp hi)
  let r : X.1 ⟶ Y := RepCat.ofMat q ((mem_arrows b hb _ _ q).mp hr)
  exact ⟨X,⟨⟨i,r,RepCat.hom_ext h⟩⟩⟩

include e in
theorem semisimple : IsSemisimpleRing H :=
  e.toRingEquiv.isSemisimpleRing_iff.mpr (by unfold SplitAlg; infer_instance)

end Dominance

end LeanK6.Divisibility.General
