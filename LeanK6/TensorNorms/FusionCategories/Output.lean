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
public import LeanK6.TensorNorms.FusionCategories.Input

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

open CategoryTheory.Limits LeanK6.Ultra LeanK6.Orthogonal

attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {S : Type} [Fintype S] {A : S → Letter.{0} t (read b)}
  (hA : Simple.Family A) [HasFiniteBiproducts (Center (RepCat (Local p) H))]
  (D : TwoSided (Center (RepCat (Local p) H))) {N : ℕ} (Q : Central b hb N)

local notation "K" => Local p
local notation "T" => simples b hb hs hA
local notation "ℱ" => F (Local p) H
local notation "R" => realize b hb hs
local notation "J" => chart b hb hs hA D
local notation "𝓘" => present b hb hs hA D

variable {hs hA D Q} (E : ForgottenNorms (input hs hA D Q))

def output : Forgotten b hb where
  gauge u v := E.s (𝓘 u).word (𝓘 v).word ∘ toC (𝓘 u).e (𝓘 v).e
  norm u v := (E.norm _ _).pullback (toC (𝓘 u).e (𝓘 v).e).toLinearMap (toC (𝓘 u).e (𝓘 v).e).injective
  C := E.c
  nonneg := E.nonneg
  gap u v e he := by
    let i := toC (𝓘 u).e (𝓘 v).e
    let j := toC (𝓘 v).e (𝓘 u).e
    have : Module.Finite K (objC T D ℱ (𝓘 u).word ⟶ objC T D ℱ (𝓘 v).word) :=
      Module.Finite.equiv i
    refine gap_transport (E.norm _ _) (fun x r h => local_spherical p x r h) (ν_surjective p)
      i.symm j.symm e (E.gap _ _ _ fun g f => ?_)
    refine (he (j.symm g) (i.symm f)).trans ?_
    refine (toC_trace (𝓘 u).e (𝓘 v).e (i.symm f) (j.symm g)).symm.trans ?_
    exact congrArg₂ (fun f g => Matrix.trace (RepCat.mat (f ≫ g))) (i.apply_symm_apply f)
      (j.apply_symm_apply g)
  comp u v w g f := by
    refine (E.comp _ _ _ (toC (𝓘 u).e (𝓘 v).e f) (toC (𝓘 v).e (𝓘 w).e g)).trans_eq ?_
    exact congrArg (E.s _ _) (toC_comp _ _ _ f g).symm
  tensor u v w z f h := by
    refine Eq.trans (congrArg (E.s _ _) ?_) (E.tensor (𝓘 u).word (𝓘 v).word (𝓘 w).word (𝓘 z).word
      (toC (𝓘 u).e (𝓘 v).e f) (toC (𝓘 w).e (𝓘 z).e h))
    exact toC_tensor _ _ _ _ f h
  unit := (congrArg (E.s _ _) toC_unit).trans E.unit

theorem gauge_at (u v : Words t b) (f : arrows (R u).1.R (R v).1.R) :
    (output E).gauge (R u).2 (R v).2 f = E.s u v (toC (J u) (J v) f) := by
  change E.s (𝓘 (R u).2).word (𝓘 (R v).2).word
    (toC (𝓘 (R u).2).e (𝓘 (R v).2).e f) = _
  rw [present_realize,present_realize]

theorem controls_at (u v : Words t b) (f : Maps (R u).1 (R v).1) :
    Q.r (R u).2 (R v).2 f ≤ (output E).gauge (R u).2 (R v).2 ⟨f.val,f.property.1⟩ := by
  obtain ⟨a,rfl⟩ := (coordinates (J u) (J v)).surjective f
  rw [gauge_at]
  refine (E.above u v a).trans_eq ?_
  exact congrArg (E.s u v) (toC_val (J u) (J v) a).symm

theorem controls : Q.Controls (output E) := by
  have h (x y : PresentedWord b hb) (f : Maps x.1 y.1) :
      Q.r x.2 y.2 f ≤ (output E).gauge x.2 y.2 ⟨f.val,f.property.1⟩ := by
    obtain ⟨u,rfl⟩ := (presentation b hb hs hA D).surjective x
    obtain ⟨v,rfl⟩ := (presentation b hb hs hA D).surjective y
    exact controls_at E u v f
  exact fun {_ _} u v f => h ⟨_,u⟩ ⟨_,v⟩ f

end LeanK6.Divisibility.General
