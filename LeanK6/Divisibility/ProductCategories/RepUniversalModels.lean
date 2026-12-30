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
public import LeanK6.Divisibility.ProductCategories.RepUniversalTransport
public import LeanK6.Divisibility.ProductCategories.RepEquivalence
public import LeanK6.TensorNorms.SimpleObjects.Concrete

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped Kronecker

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Universal

variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasFiniteBiproducts D]

section Ordinary

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))

local notation "𝒞" => RepCat K H
local notation "𝓔" => RepCat K E
local notation "O" => ordinary b hb be hbe

namespace RepBlocks

def simples : Simples K 𝒞 (Fin n) where
  obj := Fus.Labels.ofSimple (standard b hb)
  nonzero i h := by
    change 𝟙 (standard b hb i) = 0 at h
    have e := congrArg RepCat.mat h
    rw [RepCat.mat_id, RepCat.mat_zero] at e
    change (1 : Matrix (Fin (d i)) (Fin (d i)) K) = 0 at e
    exact one_ne_zero e
  scalar i f := by
    change standard b hb i ⟶ standard b hb i at f
    have e := (mem_arrows b hb _ _ _).mpr (RepCat.maps f)
    unfold standard at e
    rw [rep_act] at e
    exact ⟨_, RepCat.hom_ext (Split.schur e)⟩
  distinct i j h f := by
    change standard b hb i ⟶ standard b hb j at f
    have e := (mem_arrows b hb _ _ _).mpr (RepCat.maps f)
    unfold standard at e
    rw [rep_act, rep_act] at e
    exact RepCat.hom_ext (Split.schur_off h e)
  split X := by
    refine ⟨fun i => (cuts b hb X i).rank, fun i a => colHom b hb X ⟨i,a⟩,
      fun i a => rowHom b hb X ⟨i,a⟩, ?_⟩
    apply RepCat.hom_ext
    rw [RepCat.mat_sum, RepCat.mat_id]
    simp only [RepCat.mat_sum]
    simpa only [Fintype.sum_sigma] using!
      LeanK6.TraceBounds.Center.total (toAct b hb X.ρ) (cuts b hb X)

end RepBlocks

variable [Linear K D]

def ordinaryDeligne : Rex K 𝓔 D ≌ Birex K 𝒞 D := by
  letI := repSums K H
  letI := repSums K E
  haveI : (Mat_.lift O).IsEquivalence := (ordinaryEquivalence b hb be hbe).isEquivalence_functor
  exact deligneVia (RepBlocks.simples b hb) O

theorem ordinaryDeligne_obj (F : Rex K 𝓔 D) :
    ((ordinaryDeligne b hb be hbe).functor.obj F).obj = (purePair K 𝒞 ⋙ O) ⋙ F.obj := rfl

theorem ordinaryDeligne_map {F G : Rex K 𝓔 D} (a : F ⟶ G) (X : 𝒞 × 𝒞) :
    ((ordinaryDeligne b hb be hbe).functor.map a).hom.app X =
      a.hom.app ((purePair K 𝒞 ⋙ O).obj X) := rfl

instance : (ordinaryDeligne b hb be hbe (D := D)).functor.Additive where
  map_add := rfl

instance : (ordinaryDeligne b hb be hbe (D := D)).functor.Linear K where
  map_smul _ _ := rfl

end Ordinary

section Central
open LeanK6.Ultra

variable {p : ℕ} [Fact p.Prime] {H E ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι (Local p) H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (ι × ι) (Local p) E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝒦" => Center (RepCat K H)
local notation "𝒵" => Center (RepCat K E)
local notation "G" => pairs b hb hs be hbe he hse

variable [Linear (Local p) D]

def centerSimples : Σ n : ℕ, Simples K 𝒦 (Fin n) := by
  apply Classical.choice
  obtain ⟨m, _, _, hΛ, _⟩ := Simple.central_simples b hb hs
  exact ⟨⟨m, General.simples b hb hs hΛ⟩⟩

def centerDeligne : Rex K 𝒵 D ≌ Birex K 𝒦 D := by
  letI := finiteSums b hb hs
  letI := finiteSums be hbe hse
  haveI : (Mat_.lift G).IsEquivalence :=
    (centerEquivalence b hb hs be hbe he hse).isEquivalence_functor
  exact deligneVia (centerSimples b hb hs).2 G

theorem centerDeligne_obj (F : Rex K 𝒵 D) :
    ((centerDeligne b hb hs be hbe he hse).functor.obj F).obj =
      (purePair K 𝒦 ⋙ G) ⋙ F.obj := rfl

theorem centerDeligne_map {F F' : Rex K 𝒵 D} (a : F ⟶ F') (X : 𝒦 × 𝒦) :
    ((centerDeligne b hb hs be hbe he hse).functor.map a).hom.app X =
      a.hom.app ((purePair K 𝒦 ⋙ G).obj X) := rfl

instance : (centerDeligne b hb hs be hbe he hse (D := D)).functor.Additive where
  map_add := rfl

instance : (centerDeligne b hb hs be hbe he hse (D := D)).functor.Linear K where
  map_smul _ _ := rfl

end Central

end LeanK6.Divisibility.ProductCenter
end
