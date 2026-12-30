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
public import LeanK6.TensorNorms.FusionNorms.LiftSquare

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


namespace ScalarLift
open RepCat.ScalarSpace LeanK6.Statements.Lifting

variable [F.Monoidal] [FiniteDimensional (Local p) H] [IsSemisimpleRing H]
    (P : Expression T.obj.Index) {B : RepCat (Local p) H}
    (q : objC T D F P ⟶ B) (hB : ¬ IsZero B) (hq : Epi q)

local notation "hs" => LeanK6.TraceBounds.AntipodeTrace.antipode_involutive (K := Local p) (H := H)

abbrev object : RepCat (Local p) H := (RepCat.ScalarSpace.T q hs).obj

def inclusion : object P q ⟶ objC T D F (P.tensor P.dual) :=
  (RepCat.ScalarSpace.T q hs).ι ≫ (D.squareIso (F := F) (T.word D P)).inv

instance mono : Mono (inclusion P q) := by
  unfold inclusion
  infer_instance

def scalar : object P q ⟶ 𝟙_ (RepCat (Local p) H) := ℓ q hs hB hq

theorem inclusion_project :
    inclusion P q ≫ (D.squareIso (F := F) (T.word D P)).hom ≫ project q =
      scalar P q hB hq ≫ line q hs := by
  rw [inclusion,Category.assoc,Iso.inv_hom_id_assoc]
  exact condition q hs hB hq

theorem factor_iff {Y : RepCat (Local p) H} (t : Y ⟶ objC T D F (P.tensor P.dual))
    (l : Y ⟶ 𝟙_ (RepCat (Local p) H)) :
    (∃ u : Y ⟶ object P q, u ≫ inclusion P q = t ∧ u ≫ scalar P q hB hq = l) ↔
      let _ : Nonempty B.V := (RepCat.nonzero_iff B).mp hB
      ∀ v, ∃ h : D.square F (T.word D P) *ᵥ (RepCat.mat t *ᵥ v) ∈ subT (RepCat.mat q),
        (RepCat.mat l *ᵥ v) () = ell (RepCat.surjective_of_epi q hq) ⟨_,h⟩ := by
  let e := D.squareIso (F := F) (T.word D P)
  have a := RepCat.ScalarSpace.factor_iff q hs hB hq (t ≫ e.hom) l
  have ce : (∃ u : Y ⟶ object P q, u ≫ inclusion P q = t ∧ u ≫ scalar P q hB hq = l) ↔
      ∃ u : Y ⟶ object P q, u ≫ (RepCat.ScalarSpace.T q hs).ι = t ≫ e.hom ∧
        u ≫ scalar P q hB hq = l := by
    refine exists_congr fun u => and_congr_left fun _ => ?_
    change u ≫ (RepCat.ScalarSpace.T q hs).ι ≫ e.inv = t ↔ _
    rw [← Category.assoc]
    exact e.comp_inv_eq
  refine ce.trans (a.trans ?_)
  simp only [e,RepCat.mat_comp,← Matrix.mulVec_mulVec,TwoSided.mat_squareIso]
  rfl

end ScalarLift

end LeanK6.Statements.Fusion
end
