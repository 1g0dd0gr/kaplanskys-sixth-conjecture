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
public import LeanK6.TensorNorms.FusionNorms.Bridge
public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.Algebra.Splittings.TracePerfect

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

section Coordinate

variable {L V : Type} [Field L] [Fintype V] [DecidableEq V]

theorem contract_right (A : Matrix V V L) :
    Duality.cap L V * (A ⊗ₖ (1 : Matrix V V L)) * Duality.cup L V =
      Matrix.trace A • (1 : Matrix Unit Unit L) := by
  ext i j
  simp [Duality.cap,Duality.cup,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Matrix.trace]

theorem contract_left (A : Matrix V V L) :
    Duality.cap L V * ((1 : Matrix V V L) ⊗ₖ A) * Duality.cup L V =
      Matrix.trace A • (1 : Matrix Unit Unit L) := by
  ext i j
  simp [Duality.cap,Duality.cup,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Matrix.trace]

variable {H ι : Type} [Ring H] [HopfAlgebra L H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι L H} {hb : Fits b t}
  {𝒦 : Type u} [Category.{v} 𝒦] [Preadditive 𝒦] [Linear L 𝒦]
  [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] {D : TwoSided 𝒦} {F : 𝒦 ⥤ Center (RepCat L H)}
  [F.Monoidal] [F.Faithful] [(F ⋙ Center.forget (RepCat L H)).Additive]
  [(F ⋙ Center.forget (RepCat L H)).Linear L]

theorem TwoSided.trace_geometry
    (hF : D.Spherical F) (hs : Function.Involutive (HopfAlgebra.antipode L (A := H)))
    {X : 𝒦} {U : LeanK6.Power.Half.Double.Letter.{0} t (read b)} (e : LeanK6.Simple.Iso (img b hb F X) U)
    (f : X ⟶ X) :
    D.coev X ≫ (f ▷ D.dual X) ≫ D.evR X = traceK F f • 𝟙 (𝟙_ 𝒦) ∧
    D.coevR X ≫ (D.dual X ◁ f) ≫ D.ev X = traceK F f • 𝟙 (𝟙_ 𝒦) := by
  let u := isoU (b := b) (hb := hb) (F := F)
  let d := D.isoD hs e
  have ht := trace_val F e e f (𝟙 X)
  rw [val_id, Matrix.mul_one, Category.id_comp] at ht
  constructor
  · apply valLin_injective u u
    rw [map_smul]
    change val u u _ = _ • val u u (𝟙 _)
    rw [val_id, val_comp u (isoT e d) u, val_comp (isoT e d) (isoT e d) u,
      val_whisker_right, show val (isoT e d) u (D.evR X) = Duality.cap L U.V from D.val_evR hs e hF,
      show val u (isoT e d) (D.coev X) = Duality.cup L U.V from D.val_coev hs e,
      contract_right, ht]
  · apply valLin_injective u u
    rw [map_smul]
    change val u u _ = _ • val u u (𝟙 _)
    rw [val_id, val_comp u (isoT d e) u, val_comp (isoT d e) (isoT d e) u,
      val_whisker_left, show val (isoT d e) u (D.ev X) = Duality.cap L U.V from D.val_ev hs e,
      show val u (isoT d e) (D.coevR X) = Duality.cup L U.V from D.val_coevR hs e hF,
      contract_left, ht]

end Coordinate


variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  {𝒦 : Type u} [Category.{v} 𝒦] [Preadditive 𝒦] [Linear (Local p) 𝒦] {S : Type} [Fintype S]
  [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] {T : Simples (Local p) 𝒦 S} {D : TwoSided 𝒦}
  {F : 𝒦 ⥤ Center (RepCat (Local p) H)}


theorem WordNorms.categorical_trace [FiniteDimensional (Local p) H] [IsSemisimpleRing H]
    [F.Monoidal] [(F ⋙ Center.forget (RepCat (Local p) H)).Additive]
    [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)]
    {c₀ : ℝ} (Q : WordNorms T D F c₀) (hF : D.Spherical F) {X : 𝒦} (f : X ⟶ X) :
    D.coev X ≫ (f ▷ D.dual X) ≫ D.evR X = traceK F f • 𝟙 (𝟙_ 𝒦) ∧
    D.coevR X ≫ (D.dual X ◁ f) ≫ D.ev X = traceK F f • 𝟙 (𝟙_ 𝒦) := by
  let : F.Faithful := Q.faithful
  obtain ⟨m,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed (Local p) H
  have hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)) :=
    LeanK6.TraceBounds.AntipodeTrace.antipode_involutive
  let b := splitBasis (F := Local p) (d := d) e
  have hb : Fits b (matrixTable d) := split_fits e
  exact D.trace_geometry hF hs (LeanK6.Simple.Iso.refl (img b hb F X)) f

end LeanK6.Statements.Fusion
end
