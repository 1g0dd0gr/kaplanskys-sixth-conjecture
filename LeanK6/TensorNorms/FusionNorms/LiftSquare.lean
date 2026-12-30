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
public import LeanK6.TensorNorms.FusionNorms.General
public import LeanK6.TensorNorms.FusionNorms.ScalarSpace

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix Module Limits
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Ultra LeanK6.Orthogonal
open LeanK6.Flag.TensorSlots LeanK6.Exhaust
open scoped Kronecker
attribute [local implicit_reducible] LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

universe v u

variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  {𝒦 : Type u} [Category.{v} 𝒦] [Preadditive 𝒦] [Linear (Local p) 𝒦] {S : Type} [Fintype S]
  [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] {T : Simples (Local p) 𝒦 S} {D : TwoSided 𝒦}
  {F : 𝒦 ⥤ Center (RepCat (Local p) H)}


section Square
open LeanK6.Statements.Lifting

/-- The structural isomorphism F(X ⊗ Y) → F(X) ⊗ F(Y) as a matrix. -/
def splitMat (F : 𝒦 ⥤ Center (RepCat (Local p) H)) [F.Monoidal] (X Y : 𝒦) :
    Matrix ((F.obj X).1.V × (F.obj Y).1.V) (F.obj (X ⊗ Y)).1.V (Local p) :=
  RepCat.mat (Functor.OplaxMonoidal.δ F X Y).f

/-- The isomorphism F(X ⊗ X^*) → V ⊗ V^*, V = F(X), in the basis of V and the dual basis.
The pairing of V^* = F(X^*) and V is the image of the evaluation of K. -/
def TwoSided.square (D : TwoSided 𝒦) (F : 𝒦 ⥤ Center (RepCat (Local p) H)) [F.Monoidal] (X : 𝒦) :
    Matrix ((F.obj X).1.V × (F.obj X).1.V) (F.obj (X ⊗ D.dual X)).1.V (Local p) :=
  ((1 : Matrix (F.obj X).1.V (F.obj X).1.V (Local p)) ⊗ₖ
    (Matrix.of fun x y => pairingMat F (D.ev X) y x :
      Matrix (F.obj X).1.V (F.obj (D.dual X)).1.V (Local p))) *
    splitMat F X (D.dual X)

section
variable [F.Monoidal] {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t} (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {X : 𝒦} {U : LeanK6.Power.Half.Double.Letter.{0} t (read b)}

variable (b hb D F X) in
/-- `TwoSided.square` with the index types used in coordinates. -/
def squareB : Matrix ((img b hb F X).V × (img b hb F X).V) (img b hb F (X ⊗ D.dual X)).V
    (Local p) := D.square F X

variable (D) in
omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem square_coords (e : LeanK6.Simple.Iso (img b hb F X) U) :
    squareB D F b hb X * (isoT e (D.isoD hs e)).g = e.g ⊗ₖ e.fᵀ := by
  let f₀ : Matrix (img b hb F X).V (img b hb F (D.dual X)).V (Local p) :=
    Matrix.of fun x y => pairingMat F (D.ev X) y x
  have h : (D.isoD hs e).f = e.gᵀ * f₀ := by
    ext u a
    have k := congrFun (congrFun (val_change (LeanK6.Simple.Iso.refl (img b hb F (D.dual X))) e
      (D.ev X)) ()) (a,u)
    refine k.trans ?_
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a (fun z _ hz => by
      rw [Matrix.kronecker_apply]
      change _ * ((1 : Matrix (img b hb F (D.dual X)).V (img b hb F (D.dual X)).V (Local p)) z a * _) = 0
      rw [Matrix.one_apply_ne hz,zero_mul,mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Matrix.kronecker_apply,pairingMat_val]
    change _ * ((1 : Matrix (img b hb F (D.dual X)).V (img b hb F (D.dual X)).V (Local p)) a a * _) = _
    rw [Matrix.one_apply_eq,one_mul,mul_comm]
    rfl
  have h' : f₀ * (D.isoD hs e).g = e.fᵀ := by
    have k : e.fᵀ * e.gᵀ = 1 := by rw [← Matrix.transpose_mul,e.gf,Matrix.transpose_one]
    let f₁ : Matrix U.V (img b hb F (D.dual X)).V (Local p) := (D.isoD hs e).f
    let g₁ : Matrix (img b hb F (D.dual X)).V U.V (Local p) := (D.isoD hs e).g
    have n : f₁ * g₁ = 1 := (D.isoD hs e).fg
    have h₁ : f₁ = e.gᵀ * f₀ := h
    change f₀ * g₁ = _
    rw [← Matrix.mul_one e.fᵀ,← n,h₁,← Matrix.mul_assoc,← Matrix.mul_assoc,k,Matrix.one_mul]
  change ((1 : Matrix (img b hb F X).V (img b hb F X).V (Local p)) ⊗ₖ f₀) *
    deltaM b hb F X (D.dual X) * (muM b hb F X (D.dual X) * (e.g ⊗ₖ (D.isoD hs e).g)) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (deltaM b hb F X (D.dual X)),delta_mu,Matrix.one_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,h']
end

end Square

open LeanK6.IntegralTensors.RegularMeridian LeanK6.TraceBounds

theorem contra_action {L A ι : Type} [Field L] [Ring A] [HopfAlgebra L A]
    [Fintype ι] [DecidableEq ι] {t : Table ι} (b : Basis ι L A) (hb : Fits b t)
    (P : RepCat L A) :
    toAct b hb (P.contragredient).ρ = Center.dual b hb (toAct b hb P.ρ) := by
  have e : (toAct b hb (P.contragredient).ρ).mat =
      (Center.dual b hb (toAct b hb P.ρ)).mat := by
    funext j
    rw [Center.dual_entry]
    change Rep.dual P.ρ (b j) = (∑ i, _ • P.ρ (b i))ᵀ
    rw [Rep.dual_apply, Center.anti_exp b j, map_sum]
    simp only [map_smul]
  revert e
  generalize toAct b hb (P.contragredient).ρ = X
  generalize Center.dual b hb (toAct b hb P.ρ) = Y
  intro e
  cases X; cases Y; cases e; rfl

section Compare
variable [F.Monoidal] [FiniteDimensional (Local p) H] [IsSemisimpleRing H]
    (D : TwoSided 𝒦) (X : 𝒦)

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem TwoSided.square_exists :
    ∃ u : (F.obj (X ⊗ D.dual X)).1 ≅ RepCat.ScalarSpace.ambient (F.obj X).1,
      RepCat.mat u.hom = D.square F X := by
  classical
  obtain ⟨m,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed (Local p) H
  let b := splitBasis (F := Local p) (d := d) e
  have hb : Fits b (matrixTable d) := split_fits e
  let hs := AntipodeTrace.antipode_involutive (K := Local p) (H := H)
  let c := LeanK6.Simple.Iso.refl (img b hb F X)
  let a := isoT c (D.isoD hs c)
  let P := (F.obj X).1
  let Y := RepCat.ScalarSpace.ambient P
  let U := LeanK6.Power.Half.Double.Letter.tensor b hb (read_valid b hb)
      (img b hb F X) (State.contra b hb hs (img b hb F X))
  have hu : toAct b hb Y.ρ = U.R := by
    change toAct b hb (Rep.pair P.ρ P.contragredient.ρ) = _
    rw [toAct_pair,contra_action]
    rfl
  have hf : Rep.Hom (F.obj (X ⊗ D.dual X)).1.ρ Y.ρ a.f := by
    apply (mem_arrows b hb _ _ _).mp
    rw [hu]
    exact a.hf.1
  have hg : Rep.Hom Y.ρ (F.obj (X ⊗ D.dual X)).1.ρ a.g := by
    apply (mem_arrows b hb _ _ _).mp
    rw [hu]
    exact a.hg.1
  refine ⟨⟨RepCat.ofMat a.f hf,RepCat.ofMat a.g hg,
    RepCat.hom_ext a.gf,RepCat.hom_ext a.fg⟩,?_⟩
  let M : Matrix U.V (img b hb F (X ⊗ D.dual X)).V (Local p) := squareB D F b hb X
  have eq : M * a.g = 1 := by
    have h := square_coords D hs c
    change M * a.g = ((1 : Matrix P.V P.V _) ⊗ₖ (1 : Matrix P.V P.V _)ᵀ) at h
    rwa [Matrix.transpose_one,Matrix.one_kronecker_one] at h
  change a.f = M
  rw [← Matrix.one_mul a.f,← eq,Matrix.mul_assoc,a.gf,Matrix.mul_one]

def TwoSided.squareIso :
    (F.obj (X ⊗ D.dual X)).1 ≅ RepCat.ScalarSpace.ambient (F.obj X).1 :=
  (D.square_exists (F := F) X).choose

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem TwoSided.mat_squareIso :
    RepCat.mat (D.squareIso (F := F) X).hom = D.square F X :=
  (D.square_exists (F := F) X).choose_spec

end Compare

end LeanK6.Statements.Fusion
end
