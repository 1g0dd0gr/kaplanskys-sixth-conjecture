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
public import LeanK6.Divisibility.ProductCategories.Braiding
public import LeanK6.Divisibility.ProductCategories.Constraints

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

namespace Pair
variable {k : Type} {C : Type 1} [Category.{0} C] [MonoidalCategory C]

def reversed (X Y : Pair k C) : Pair k C := ⟨X.left ⊗ Y.left,Y.right ⊗ X.right⟩

def one : Pair k C := ⟨𝟙_ C, 𝟙_ C⟩

end Pair

section
variable {be hbe}

def makeIso {X Y : CategoryTheory.Center (RepCat (Local p) E)}
  {S T : Letter.{0} (times t t) (read be)}
  (x : LeanK6.Simple.Iso (img be hbe (General.F K E) X) S)
  (y : LeanK6.Simple.Iso (img be hbe (General.F K E) Y) T)
  (e : S.V ≃ T.V) (h : perm K e ∈ Maps S T) : X ≅ Y := by
  have h' : perm K e.symm ∈ Maps T S :=
    maps_inverse h (perm_inverse K e) (perm_cancel K e)
  refine ⟨fromMat x y ⟨_,h⟩,fromMat y x ⟨_,h'⟩,?_,?_⟩
  · apply val_ext x x
    rw [val_comp _ y,val_fromMat,val_fromMat,val_id]
    exact perm_inverse K e
  · apply val_ext y y
    rw [val_comp _ x,val_fromMat,val_fromMat,val_id]
    exact perm_cancel K e

end

theorem exterior_maps {S T S' T' : Letter.{0} t (read b)}
    {f : Matrix S'.V S.V K} {g : Matrix T'.V T.V K} (hf : f ∈ Maps S S') (hg : g ∈ Maps T T') :
    f ⊗ₖ g ∈ Maps (exterior b hb hs he S T) (exterior b hb hs he S' T') := by
  rw [← show _ = f ⊗ₖ g from separate_tmul b hb hs he S T S' T' ⟨_,hf⟩ ⟨_,hg⟩]
  exact Subtype.property _

abbrev asTile (X : P) : Tile b hb :=
  ⟨L X.left,L X.right,.atom _,.atom _⟩

local notation "A" => asTile b hb

theorem reversed_mem (X Y : P) :
    perm K ((A X).arrange (A Y)) ∈
      Maps (Letter.tensor be hbe (read_valid be hbe) (U X) (U Y)) (U (X.reversed Y)) := by
  have h := exterior_maps b hb hs be he (tensorIso b hb X.left Y.left).hg
    (tensorIso b hb Y.right X.right).hg
  change (1 : Matrix (X.left.1.V × Y.left.1.V) (X.left.1.V × Y.left.1.V) K) ⊗ₖ
    (1 : Matrix (Y.right.1.V × X.right.1.V) (Y.right.1.V × X.right.1.V) K) ∈ _ at h
  rw [Matrix.one_kronecker_one] at h
  have a := Maps.comp h (Tile.arrange_mem be hbe (hs:=hs) (he:=he) (A X) (A Y))
  rw [Matrix.one_mul] at a
  exact a

theorem unit_mem :
    perm K unitPair.symm ∈ Maps (Letter.empty be hbe (read_valid be hbe)) (U Pair.one) := by
  have h := exterior_maps b hb hs be he (unitIso b hb).hg (unitIso b hb).hg
  change (1 : Matrix Unit Unit K) ⊗ₖ (1 : Matrix Unit Unit K) ∈ _ at h
  rw [Matrix.one_kronecker_one] at h
  have a := Maps.comp h (maps_inverse (Tile.star_mem (hb:=hb) be hbe hs he)
    (perm_inverse K unitPair) (perm_cancel K unitPair))
  rw [Matrix.one_mul] at a
  exact a

def tensorator (X Y : P) :
    (G).obj X ⊗ (G).obj Y ≅ (G).obj (X.reversed Y) :=
  makeIso (isoT (I X) (I Y)) (I (X.reversed Y)) _ (reversed_mem b hb hs be hbe he X Y)

def unitor : 𝟙_ (Center (RepCat K E)) ≅ (G).obj Pair.one :=
  makeIso (isoU (b:=be) (hb:=hbe) (F:=General.F K E)) (I Pair.one) _
    (unit_mem b hb hs be hbe he)

def centered : Constraints (G) where
  tensor := Pair.reversed
  unit := Pair.one
  μ := tensorator b hb hs be hbe he hse
  ε := unitor b hb hs be hbe he hse

end LeanK6.Divisibility.ProductCenter
end
