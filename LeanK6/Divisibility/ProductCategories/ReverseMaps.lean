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
public import LeanK6.Divisibility.ProductCategories.Reverse

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LeanK6.Ultra
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p : ℕ} [Fact p.Prime] {H E ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι (Local p) H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (ι × ι) (Local p) E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝒞" => RepCat K H
local notation "𝒦" => Center (RepCat K H)
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "P" => Pair K 𝒦
local notation "L" => img b hb (General.F K H)
local notation "G" => pairs b hb hs be hbe he hse
local notation "U" => pairLetter b hb hs be he

local notation "R" => outer b hb be hbe
local notation "O" => ordinary b hb be hbe

local notation "I" => pairIso b hb hs be hbe he hse
local notation "B" => frame b hb
local notation "𝓛" => Center (RepCat K E)

local notation "C₀" => centered b hb hs be hbe he hse
local notation "A" => asTile b hb
local notation "μ₀" => tensorator b hb hs be hbe he hse

theorem mat_tensorator (X Y : P) :
    RepCat.mat (μ₀ X Y).hom.f = perm K ((A X).arrange (A Y)) := by
  let V := ((A X).join (A Y)).V
  change (1 : Matrix V V K) * perm K ((A X).arrange (A Y)) *
      (((1 : Matrix (A X).V (A X).V K) ⊗ₖ (1 : Matrix (A Y).V (A Y).V K)) *
       (1 : Matrix ((A X).V × (A Y).V) ((A X).V × (A Y).V) K)) = _
  rw [Matrix.one_kronecker_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

theorem mat_tensorator_inv (X Y : P) :
    RepCat.mat (μ₀ X Y).inv.f = perm K ((A X).arrange (A Y)).symm := by
  let V := ((A X).join (A Y)).V
  change ((1 : Matrix ((A X).V × (A Y).V) ((A X).V × (A Y).V) K) *
      ((1 : Matrix (A X).V (A X).V K) ⊗ₖ (1 : Matrix (A Y).V (A Y).V K))) *
      perm K ((A X).arrange (A Y)).symm * (1 : Matrix V V K) = _
  rw [Matrix.one_kronecker_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

theorem mat_unitor :
    RepCat.mat (unitor b hb hs be hbe he hse).hom.f = perm K unitPair.symm := by
  change (1 : Matrix (Unit × Unit) (Unit × Unit) K) * perm K unitPair.symm *
    (1 : Matrix Unit Unit K) = _
  rw [Matrix.one_mul,Matrix.mul_one]

abbrev Pair.pure {k : Type} [Field k] {C : Type 1} [Category.{0} C] [Preadditive C]
    [Linear k C] (X Y : Pair k C) (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right) :
    X ⟶ Y := f ⊗ₜ[k] g

theorem mat_tensor_f {k J : Type} [Field k] [Ring J] [HopfAlgebra k J]
    {X X' Y Y' : Center (RepCat k J)} (f : X ⟶ X') (g : Y ⟶ Y') :
    RepCat.mat (f ⊗ₘ g).f = RepCat.mat f.f ⊗ₖ RepCat.mat g.f := rfl

theorem tensor_reversed (X X' Y Y' : P) (a : X.left ⟶ X'.left) (d : X.right ⟶ X'.right)
    (f : Y.left ⟶ Y'.left) (g : Y.right ⟶ Y'.right) :
    letI := (C₀).structureOn
    Pair.pure X X' a d ⊗ₘ Pair.pure Y Y' f g =
      Pair.pure (X.reversed Y) (X'.reversed Y') (a ⊗ₘ f) (g ⊗ₘ d) := by
  let := (C₀).structureOn
  apply (G).map_injective
  rw [(C₀).tensor_map]
  apply CategoryTheory.Center.ext
  apply RepCat.hom_ext
  simp only [mat_comp_f,centered,Pair.pure]
  erw [mat_tensorator b hb hs be hbe he hse X' Y',mat_tensorator_inv b hb hs be hbe he hse X Y,
    mat_tensor_f,forget_pairMap,forget_pairMap,forget_pairMap]
  exact turnMul K (RepCat.mat a.f) (RepCat.mat d.f) (RepCat.mat f.f) (RepCat.mat g.f)

theorem braiding_inv (X Y : 𝒦) : (β_ X Y).inv.f = (X.2.β Y.1).inv := by
  apply (cancel_epi (X.2.β Y.1).hom).mp
  rw [Iso.hom_inv_id]
  exact congrArg (fun h : X ⊗ Y ⟶ X ⊗ Y => h.f) (β_ X Y).hom_inv_id

theorem braid_reversed (X Y : P) :
    letI := (C₀).structureOn
    letI := (C₀).braided
    (β_ X Y).hom =
      Pair.pure (X.reversed Y) (Y.reversed X) (β_ X.left Y.left).hom (β_ X.right Y.right).inv := by
  let := (C₀).structureOn
  let := (C₀).braided
  apply (G).map_injective
  rw [(C₀).braid_map]
  apply CategoryTheory.Center.ext
  apply RepCat.hom_ext
  simp only [mat_comp_f,centered,Pair.pure]
  erw [mat_tensorator b hb hs be hbe he hse Y X,mat_tensorator_inv b hb hs be hbe he hse X Y,
    forget_pairMap,braiding_inv]
  ext z w
  rw [mul_perm_entry,perm_mul_entry]
  exact external_half b hb hs be hbe he hse X (erase K H Y)
    z.1.2 w.1.1 z.2.1 w.2.2 z.1.1 w.1.2 z.2.2 w.2.1

end LeanK6.Divisibility.ProductCenter
end
