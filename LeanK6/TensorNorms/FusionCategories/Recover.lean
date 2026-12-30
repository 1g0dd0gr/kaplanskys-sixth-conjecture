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
public import LeanK6.TensorNorms.FusionCategories.Columns
public import LeanK6.TensorNorms.FusionCategories.Output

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
  (D : TwoSided (Center (RepCat (Local p) H)))

local notation "K" => Local p
local notation "ℱ" => F (Local p) H

open LeanK6.Statements.Lifting
open LeanK6.TraceBounds.Center (dual)

variable {X Y : Center (RepCat (Local p) H)} {P V : Letter.{0} t (read b)}
  (x : Simple.Iso (img b hb (F (Local p) H) X) P) (y : Simple.Iso (img b hb (F (Local p) H) Y) V)
  {B : Type} [Fintype B] [DecidableEq B] (A' : Action t (Local p) B)
  (q : Matrix B P.V (Local p)) (h : q ∈ arrows P.R A')

def quotient : X.1 ⟶ General.rep (V := B) b hb A' :=
  RepCat.ofMat (X := X.1) (Y := General.rep (V := B) b hb A') (q * x.f) ((mem_arrows b hb X.1.ρ (General.rep (V := B) b hb A').ρ (q * x.f)).mp (by
    rw [rep_act]
    exact arrows.comp h x.hf.1))

theorem onto (hq : Function.Surjective q.mulVecLin) :
    Function.Surjective (RepCat.mat (quotient x A' q h)).mulVecLin := by
  intro z
  obtain ⟨v,hv⟩ := hq z
  refine ⟨x.g *ᵥ v,?_⟩
  change (q * x.f) *ᵥ (x.g *ᵥ v) = z
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,x.fg,Matrix.mul_one]
  exact hv

variable [Nonempty B]

scoped instance nonempty_rep : Nonempty (rep b hb A').V := inferInstanceAs (Nonempty B)

theorem recover (hq : Function.Surjective q.mulVecLin)
    (a : arrows V.R (P.R.tensor (read_valid b hb) (dual b hb P.R)))
    (l : Y.1 ⟶ 𝟙_ (RepCat K H))
    (Hcol : ∀ v, ∃ hz : D.square ℱ X *ᵥ
        (RepCat.mat (toC y (isoT x (D.isoD hs x)) a) *ᵥ v) ∈
          subT (RepCat.mat (quotient x A' q h)),
       (RepCat.mat l *ᵥ v) () = ell (onto x A' q h hq) ⟨_,hz⟩) :
    ∃ ht : LinearMap.range a.val.mulVecLin ≤ subT q,
      toC y isoU ⟨ellBar hq a.val ht,ellBar_arrow b hb hq h a.property ht⟩ =
        l ≫ (Functor.LaxMonoidal.ε ℱ).f := by
  have eq (v : (img b hb ℱ Y).V → K) :
      D.square ℱ X *ᵥ (RepCat.mat (toC y (isoT x (D.isoD hs x)) a) *ᵥ v) =
        (x.g ⊗ₖ x.fᵀ) *ᵥ (a.val *ᵥ (y.f *ᵥ v)) := by
    let g : Matrix (img b hb ℱ (X ⊗ D.dual X)).V (P.V × P.V) K :=
      (isoT x (D.isoD hs x)).g
    let m : Matrix (P.V × P.V) V.V K := a.val
    change squareB D ℱ b hb X *ᵥ ((g * m * y.f) *ᵥ v) =
      (x.g ⊗ₖ x.fᵀ) *ᵥ (m *ᵥ (y.f *ᵥ v))
    have kg : squareB D ℱ b hb X * g = x.g ⊗ₖ x.fᵀ := square_coords D hs x
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,kg]
  obtain ⟨ht,hl⟩ := change_lift x.f x.g x.fg y.f y.g y.fg hq (onto x A' q h hq)
    rfl a.val (RepCat.mat l) (by
      intro v
      have c := Hcol v
      rw [eq v] at c
      exact c)
  refine ⟨ht,RepCat.hom_ext ?_⟩
  change epsM b hb ℱ * ellBar hq a.val ht * y.f = epsM b hb ℱ * RepCat.mat l
  rw [Matrix.mul_assoc,hl]

end LeanK6.Divisibility.General
