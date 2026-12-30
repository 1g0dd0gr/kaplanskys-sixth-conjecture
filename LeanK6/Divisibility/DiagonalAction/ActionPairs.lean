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
public import LeanK6.Divisibility.DiagonalAction.ActionModel
public import LeanK6.Divisibility.ProductCategories.RepExtension

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
  [Fintype ι] [DecidableEq ι] {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E
variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U]

open ProductCenter MonoidalOpposite
open CategoryTheory.Limits
local notation "L" => first b hb be hbe
local notation "D" => last b hb be hbe
local notation "F" => act b hb be hbe
local notation "M" => arrowsAct b hb be hbe

local notation "O" => ordinary b hb be hbe
local notation "J" => ProductCenter.pairing K 𝓒 ⋙ O
local notation "P" => ProductCenter.Pair K 𝓒

def fixed (he : read be = grid (read b) (cop (read b))) (X : 𝓒) : 𝓔 ⥤ 𝓒 :=
  letI := action b hb be hbe he
  MonoidalLeftAction.actionRight 𝓔 X

def acting (he : read be = grid (read b) (cop (read b))) (R : 𝓔) : 𝓒 ⥤ 𝓒 :=
  letI := action b hb be hbe he
  MonoidalLeftAction.actionLeft 𝓒 R

local notation "A" => fixed b hb be hbe he
local notation "B" => acting b hb be hbe he

theorem fixed_map {R S : 𝓔} (f : R ⟶ S) (X : 𝓒) :
    RepCat.mat ((A X).map f) = RepCat.mat f ⊗ₖ (1 : Matrix X.V X.V K) := rfl

theorem acting_map {X Y : 𝓒} (f : X ⟶ Y) (R : 𝓔) :
    RepCat.mat ((B R).map f) = (1 : Matrix R.V R.V K) ⊗ₖ RepCat.mat f := rfl

instance (X : 𝓒) : (A X).Additive where
  map_add {_ _} {f g} := RepCat.hom_ext (by rw [fixed_map,RepCat.mat_add,RepCat.mat_add,
    fixed_map,fixed_map,Matrix.add_kronecker])

instance (X : 𝓒) : (A X).Linear K where
  map_smul f a := RepCat.hom_ext (by rw [fixed_map,RepCat.mat_smul,RepCat.mat_smul,
    fixed_map,Matrix.smul_kronecker])

instance (R : 𝓔) : (B R).Additive where
  map_add {_ _} {f g} := RepCat.hom_ext (by rw [acting_map,RepCat.mat_add,RepCat.mat_add,
    acting_map,acting_map,Matrix.kronecker_add])

instance (R : 𝓔) : (B R).Linear K where
  map_smul f a := RepCat.hom_ext (by rw [acting_map,RepCat.mat_smul,RepCat.mat_smul,
    acting_map,Matrix.kronecker_smul])

theorem outer_factors (X : P) :
    L ((O).obj X) = (dst X.right.V).comp X.left.ρ ∧
    D ((O).obj X) = (src X.left.V).comp X.right.ρ := by
  apply factors b hb be hbe
  intro i j
  change (outer b hb be hbe X).ρ (be (i,j)) =
    (X.left.ρ (b i) ⊗ₖ (1 : Matrix X.right.V X.right.V K)) *
      ((1 : Matrix X.left.V X.left.V K) ⊗ₖ X.right.ρ (b j))
  rw [outer_basis,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

def middle (V W U : Type) : (V × W) × U ≃ (V × U) × W where
  toFun a := ((a.1.1,a.2),a.1.2)
  invFun a := ((a.1.1,a.2),a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem middle_natural {V' W' U' : Type} [Fintype V'] [DecidableEq V']
    [Fintype W'] [DecidableEq W'] [Fintype U'] [DecidableEq U']
    (f : Matrix V' V K) (g : Matrix W' W K) (h : Matrix U' U K) :
    Rep.shift K (middle V' W' U') * ((f ⊗ₖ g) ⊗ₖ h) =
      ((f ⊗ₖ h) ⊗ₖ g) * Rep.shift K (middle V W U) := by
  ext ⟨⟨i,k⟩,j⟩ ⟨⟨a,b⟩,c⟩
  rw [Rep.shift_mul,Rep.mul_shift]
  change (f i a * g j b) * h k c = (f i a * h k c) * g j b
  rw [mul_right_comm]

theorem middle_first (p : Family K H V) :
    Carries (onFst U (onFst W p)) (onFst W (onFst U p)) (Rep.shift K (middle V W U)) :=
  fun x => (middle_natural (p x) 1 1).symm

theorem middle_last (p : Family K H W) :
    Carries (onFst U (onSnd V p)) (onSnd (V × U) p) (Rep.shift K (middle V W U)) := by
  intro x
  simp only [onFst_apply,onSnd_apply,← Matrix.one_kronecker_one (m:=V) (n:=U)]
  exact (middle_natural 1 (p x) 1).symm

theorem middle_inner (p : Family K H U) :
    Carries (onSnd (V × W) p) (onFst W (onSnd V p)) (Rep.shift K (middle V W U)) := by
  intro x
  simp only [onFst_apply,onSnd_apply,← Matrix.one_kronecker_one (m:=V) (n:=W)]
  exact (middle_natural 1 1 (p x)).symm

def externalIso (X : P) (Y : 𝓒) :
    F ((O).obj X) Y ≅ (X.left ⊗ Y) ⊗ X.right := by
  refine RepCat.permIso (middle X.left.V X.right.V Y.V) ?_
  have e := outer_factors b hb be hbe X
  change Carries (F ((O).obj X) Y).ρ.toLinearMap
    (Rep.pair (Rep.pair X.left.ρ Y.ρ) X.right.ρ).toLinearMap
      (Rep.shift K (middle X.left.V X.right.V Y.V))
  rw [act_conv,e.1,e.2,pair_conv,pair_conv,onFst_conv]
  exact ((middle_first X.left.ρ.toLinearMap).mul (middle_inner Y.ρ.toLinearMap)).mul
    (middle_last X.right.ρ.toLinearMap)

theorem external_natural {X X' : P} {Y Y' : 𝓒} (f : X.left ⟶ X'.left)
    (g : X.right ⟶ X'.right) (h : Y ⟶ Y') :
    M ((O).map (f ⊗ₜ[K] g)) h ≫ (externalIso b hb be hbe X' Y').hom =
      (externalIso b hb be hbe X Y).hom ≫ ((f ⊗ₘ h) ⊗ₘ g) := by
  apply RepCat.hom_ext
  rw [RepCat.mat_comp,RepCat.mat_comp,arrowsAct_mat]
  have eq : RepCat.mat ((O).map (f ⊗ₜ[K] g)) = RepCat.mat f ⊗ₖ RepCat.mat g :=
    outerMap_pure b hb be hbe f g
  rw [eq]
  exact middle_natural (RepCat.mat f) (RepCat.mat g) (RepCat.mat h)

def externalActionFunctor (Y : 𝓒) : 𝓒 × 𝓒ᴹᵒᵖ ⥤ 𝓒 :=
  (tensorRight Y).prod (unmopFunctor 𝓒) ⋙ tensor 𝓒

def externalComparison (Y : 𝓒) :
    (J) ⋙ A Y ≅ externalActionFunctor Y :=
  NatIso.ofComponents
    (fun X => externalIso b hb be hbe ((ProductCenter.pairing K 𝓒).obj X) Y)
    (fun {X X'} f => by
      have h := external_natural b hb be hbe (X := (ProductCenter.pairing K 𝓒).obj X)
        (X' := (ProductCenter.pairing K 𝓒).obj X') f.1 f.2.unmop (𝟙 Y)
      rw [tensorHom_id] at h
      exact h)

section
variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (be : Basis (BlockIx d × BlockIx d) K E)
  (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b)))

local notation "A₀" => fixed b hb be hbe he
local notation "B₀" => acting b hb be hbe he
local notation "J₀" => ProductCenter.pairing K 𝓒 ⋙ ordinary b hb be hbe

theorem fixed_rex (X : 𝓒) : PreservesFiniteColimits (A₀ X) :=
  ordinaryRex b hb be hbe _

theorem acting_rex (R : 𝓔) : PreservesFiniteColimits (B₀ R) := by
  let := repSums K H
  exact Universal.rightExact (RepBlocks.simples b hb) _

theorem extends_uniquely (Y : 𝓒) (G : 𝓔 ⥤ 𝓒) [G.Additive] [G.Linear K]
    (g : (J₀) ⋙ G ≅ externalActionFunctor Y) :
    ∃! a : G ≅ A₀ Y, ∀ X, a.hom.app ((J₀).obj X) =
      g.hom.app X ≫ (externalComparison b hb be hbe he Y).inv.app X := by
  let := repSums K H
  let c := g ≪≫ (externalComparison b hb be hbe he Y).symm
  exact ⟨ordinaryExtension b hb be hbe G _ c,ordinaryExtension_app b hb be hbe G _ c,
    fun a h => ordinaryExtension_unique b hb be hbe G _ c a h⟩
end

end LeanK6.Divisibility.DiagonalAction
end
