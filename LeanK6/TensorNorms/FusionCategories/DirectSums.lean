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
public import LeanK6.TensorNorms.FusionCategories.Morphisms
public import LeanK6.TensorNorms.FusionNorms.Words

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

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

open CategoryTheory.Limits LeanK6.AllWords LeanK6.Flag.TensorSlots

section
variable {b hb} {X Y : Center (RepCat K H)} {U V : Letter.{0} t (read b)}
  (x : LeanK6.Simple.Iso (img b hb (F K H) X) U)
  (y : LeanK6.Simple.Iso (img b hb (F K H) Y) V)

theorem val_ext {f g : X ⟶ Y} (h : val x y f = val x y g) : f = g :=
  valLin_injective x y h

theorem val_zero : val x y 0 = 0 := map_zero (valLin x y)

theorem val_sum {I : Type} [Fintype I] (f : I → (X ⟶ Y)) :
    val x y (∑ i, f i) = ∑ i, val x y (f i) := map_sum (valLin x y) _ _

include x in
theorem hasSum {n : ℕ} {Z : Fin n → Center (RepCat K H)}
    {A : Fin n → Letter.{0} t (read b)} (P : Assembly U A)
    (e : ∀ i, LeanK6.Simple.Iso (img b hb (F K H) (Z i)) (A i)) :
    HasBiproduct Z := by
  let C : Bicone Z := {
    pt := X
    π := fun i => fromMat x (e i) ⟨_,P.hp i⟩
    ι := fun i => fromMat (e i) x ⟨_,P.hi i⟩
    ι_π := by
      intro i j
      by_cases h : i = j
      · subst j
        rw [dite_eq_left rfl,eqToHom_refl]
        apply val_ext (e i) (e i)
        rw [val_comp _ x,val_fromMat,val_fromMat,val_id]
        exact P.same i
      · rw [dite_eq_right h]
        apply val_ext (e i) (e j)
        rw [val_comp _ x,val_fromMat,val_fromMat,val_zero]
        exact P.off j i h }
  apply hasBiproduct_of_total C
  apply val_ext x x
  rw [val_sum,val_id]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) P.total
  dsimp only [C]
  rw [val_comp _ (e i),val_fromMat,val_fromMat]

end

include hb hs in
theorem finiteSums : HasFiniteBiproducts (Center (RepCat K H)) where
  out n := {
    has_biproduct := fun Z => by
      let A := fun i => img b hb (F K H) (Z i)
      let P : Assembly (State.sumWord A) A :=
        Assembly.reindex (U := A) fun i => LeanK6.Simple.Iso.refl (A i)
      exact hasSum (X := center b hb hs (State.sumWord A))
        (b := b) (hb := hb) (centerIso b hb hs _) P (fun i => LeanK6.Simple.Iso.refl _) }

end LeanK6.Divisibility.General
