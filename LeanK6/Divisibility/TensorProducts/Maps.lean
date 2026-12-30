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

public import LeanK6.Divisibility.TensorProducts.Merge
public import LeanK6.Divisibility.TensorProducts.TensorIntertwiners
public import LeanK6.TensorNorms.WordNorms.Central

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# All central morphisms between exterior boxes

The two families of generators generate independently. The second
coaction is transformed by the antipode, an invertible change of
generators, so it imposes precisely the original condition.
-/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
variable {K H ι : Type} [Field K] [Fintype ι] {t : Table ι}

def rebase {x y : Slot ι → K} (he : y = x) (U : Letter.{0} t x) : Letter.{0} t y where
  V := U.V
  R := U.R
  A := ⟨U.A.mat,by cases he; exact U.A.counital,by cases he; exact U.A.coassoc⟩
  compatible := by cases he; exact U.compatible

theorem flip_twice [DecidableEq ι] {B : Type} [Ring B] [Algebra K B]
    {x : Slot ι → K} (hs : Diagonal.InvolutiveTable x) (A : ι → B) :
    flipA x (flipA x A) = A := by
  funext i
  simp only [flipA,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,k,2,j]; rw [mul_comm]
  simp only [← Finset.sum_smul,hs _ _]
  simp [ite_smul]

theorem flip_intertwine {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : Slot ι → K) (A : ι → Matrix X X K) (B : ι → Matrix Y Y K)
    (f : Matrix Y X K) (hf : ∀ i, f * A i = B i * f) :
    ∀ i, f * flipA x A i = flipA x B i * f := by
  intro i
  simp only [flipA,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,hf]

variable [Ring H] [HopfAlgebra K H] [DecidableEq ι]
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  {y : Slot (ι × ι) → K} (he : y = grid (read b) (cop (read b)))
  (U V W Z : Letter.{0} t (read b))

def exterior (U V : Letter.{0} t (read b)) : Letter.{0} (times t t) y :=
  rebase he (box b hb hs U V)

theorem criteria (F : Matrix (W.V × Z.V) (U.V × V.V) K) :
    F ∈ Maps (exterior b hb hs he U V) (exterior b hb hs he W Z) ↔
      F ∈ LinearMap.range (TensorHomCoordinates.embed (Maps U W) (Maps V Z)) := by
  let T := oppositePair b hb hs (Pair.asPair V.R V.A V.compatible)
  let T' := oppositePair b hb hs (Pair.asPair Z.R Z.A Z.compatible)
  have hr := TensorHomCoordinates.intertwines_iff F U.R.mat W.R.mat V.R.mat Z.R.mat
    (fun i => (t.unitCoeff i : K)) (fun i => (t.unitCoeff i : K))
    U.R.unit W.R.unit V.R.unit Z.R.unit
  have ha := TensorHomCoordinates.intertwines_iff F U.A.mat W.A.mat T.A T'.A
    (counit (read b)) (counit (read b)) U.A.counital W.A.counital T.counital T'.counital
  rw [TensorHomCoordinates.mem_range]
  constructor
  · intro h
    obtain ⟨hr1,hr2⟩ := hr.mp (fun i j => h.1 (i,j))
    obtain ⟨ha1,ha2⟩ := ha.mp (fun i j => h.2 (i,j))
    refine ⟨fun i j => ⟨hr1 i j,ha1 i j⟩, fun i j => ⟨hr2 i j,?_⟩⟩
    have k := flip_intertwine (read b) (flipA (read b) V.A.mat)
      (flipA (read b) Z.A.mat) (TensorHomCoordinates.rightSlice F i j) (ha2 i j)
    rw [flip_twice (involutive_read b hs),flip_twice (involutive_read b hs)] at k
    exact k
  · rintro ⟨a,c⟩
    have k := hr.mpr ⟨fun i j => (a i j).1,fun i j => (c i j).1⟩
    have l := ha.mpr ⟨fun i j => (a i j).2,fun i j =>
      flip_intertwine (read b) V.A.mat Z.A.mat _ (c i j).2⟩
    exact ⟨fun i => k i.1 i.2, fun i => l i.1 i.2⟩

def separate :
    Maps U W ⊗[K] Maps V Z ≃ₗ[K]
      Maps (exterior b hb hs he U V) (exterior b hb hs he W Z) :=
  (LinearEquiv.ofInjective _ (TensorHomCoordinates.embed_injective (Maps U W) (Maps V Z))).trans
    (LinearEquiv.ofEq _ _ (Submodule.ext fun F => (criteria b hb hs he U V W Z F).symm))

theorem separate_tmul (f : Maps U W) (g : Maps V Z) :
    (separate b hb hs he U V W Z (f ⊗ₜ[K] g)).val = f.val ⊗ₖ g.val :=
  TensorHomCoordinates.embed_pure (Maps U W) (Maps V Z) f g

end LeanK6.TraceBounds.External
