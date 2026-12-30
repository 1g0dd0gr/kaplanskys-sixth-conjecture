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
public import Mathlib.CategoryTheory.Preadditive.Mat
public import LeanK6.TensorNorms.FusionCategories.Application
public import LeanK6.Divisibility.TensorProducts.Lower

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

structure Pair (k : Type) (C : Type 1) where
  left : C
  right : C

namespace Pair
variable {k : Type} [Field k] {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C]

abbrev Space (X Y : Pair k C) := (X.left ⟶ Y.left) ⊗[k] (X.right ⟶ Y.right)

def compose (X Y Z : Pair k C) : Space X Y →ₗ[k] Space Y Z →ₗ[k] Space X Z :=
  TensorProduct.curry ((TensorProduct.map
    (TensorProduct.lift (Linear.comp (S := k) X.left Y.left Z.left))
    (TensorProduct.lift (Linear.comp (S := k) X.right Y.right Z.right))).comp
    (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap)

theorem compose_pure {X Y Z : Pair k C}
    (a : X.left ⟶ Y.left) (b : X.right ⟶ Y.right)
    (c : Y.left ⟶ Z.left) (d : Y.right ⟶ Z.right) :
    compose X Y Z (a ⊗ₜ[k] b) (c ⊗ₜ[k] d) = (a ≫ c) ⊗ₜ[k] (b ≫ d) := by
  simp only [compose,TensorProduct.curry_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    TensorProduct.tensorTensorTensorComm_tmul,TensorProduct.map_tmul,TensorProduct.lift.tmul]
  rfl

instance : Category.{0} (Pair k C) where
  Hom := Space
  id X := (𝟙 X.left) ⊗ₜ[k] (𝟙 X.right)
  comp {X Y Z} f g := compose X Y Z f g
  id_comp {X Y} f := by
    change Space X Y at f
    induction f using TensorProduct.inductionOn with
    | tmul a b => rw [compose_pure,Category.id_comp,Category.id_comp]
    | add u v hu hv => rw [map_add,hu,hv]
  comp_id {X Y} f := by
    change Space X Y at f
    induction f using TensorProduct.inductionOn with
    | tmul a b => rw [compose_pure,Category.comp_id,Category.comp_id]
    | add u v hu hv => rw [map_add,LinearMap.add_apply,hu,hv]
  assoc {X Y Z W} f g h := by
    change Space X Y at f
    change Space Y Z at g
    change Space Z W at h
    induction f using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]
    | tmul a b =>
      induction g using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]
      | tmul c d =>
        induction h using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add,hu,hv]
        | tmul e f => simp only [compose_pure,Category.assoc]

instance : Preadditive (Pair k C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Space X Y))
  add_comp X Y Z f g h := by
    change Space X Y at f g
    change compose X Y Z (f+g) h = compose X Y Z f h + compose X Y Z g h
    rw [map_add,LinearMap.add_apply]
  comp_add X Y Z f g h := by
    change Space Y Z at g h
    exact (compose X Y Z f).map_add g h

instance : Linear k (Pair k C) where
  homModule X Y := inferInstanceAs (Module k (Space X Y))
  smul_comp X Y Z r f g := by
    change Space X Y at f
    change compose X Y Z (r • f) g = r • compose X Y Z f g
    rw [map_smul,LinearMap.smul_apply]
  comp_smul X Y Z f r g := by
    change Space Y Z at g
    exact (compose X Y Z f).map_smul r g

end Pair

section Matrices
variable {C D : Type 1} [Category.{0} C] [Preadditive C]
  [Category.{0} D] [Preadditive D] [HasFiniteBiproducts D]
  (F : C ⥤ D) [F.Additive]

theorem lift_faithful [F.Faithful] : (Mat_.lift F).Faithful where
  map_injective {M N} f g h := by
    change biproduct.matrix (fun i j => F.map (f i j)) =
      biproduct.matrix (fun i j => F.map (g i j)) at h
    apply Mat_.hom_ext
    intro i j
    apply F.map_injective
    simpa only [biproduct.matrix_components] using
      congrArg (fun a => biproduct.components a i j) h

theorem lift_full [F.Full] : (Mat_.lift F).Full where
  map_surjective {M N} f := by
    change (⨁ fun i => F.obj (M.X i)) ⟶ (⨁ fun j => F.obj (N.X j)) at f
    refine ⟨fun i j => F.preimage (biproduct.components f i j), ?_⟩
    change biproduct.matrix (fun i j => F.map (F.preimage (biproduct.components f i j))) = f
    simp only [Functor.map_preimage,biproduct.components_matrix]

def sumIso {ι : Type} [Fintype ι] (U : ι → D) (Z : D)
    (i : ∀ a, U a ⟶ Z) (q : ∀ a, Z ⟶ U a)
    (same : ∀ a, i a ≫ q a = 𝟙 _) (off : ∀ a b, a ≠ b → i a ≫ q b = 0)
    (total : ∑ a, q a ≫ i a = 𝟙 Z) : (⨁ U) ≅ Z where
  hom := biproduct.desc i
  inv := biproduct.lift q
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro a
    apply biproduct.hom_ext
    intro b
    rw [biproduct.ι_desc_assoc,Category.comp_id,Category.assoc,biproduct.lift_π]
    by_cases e : a = b
    · subst b
      rw [biproduct.ι_π_self]
      exact same a
    · rw [biproduct.ι_π_ne _ e]
      exact off a b e
  inv_hom_id := by rw [biproduct.lift_desc,total]

end Matrices

open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped Kronecker
section
variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode K (A := E)))

local notation "𝒦" => Center (RepCat K H)
local notation "𝓛" => Center (RepCat K E)
local notation "P" => Pair K 𝒦
local notation "L" => img b hb (General.F K H)

abbrev frame (X : 𝒦) := LeanK6.Simple.Iso.refl (L X)

abbrev pairLetter (X : P) :=
  exterior b hb hs he (L X.left) (L X.right)

local notation "U" => pairLetter b hb hs be he
local notation "B" => frame b hb

abbrev pairObj (X : P) := center be hbe hse (U X)
local notation "J" => pairObj b hb hs be hbe he hse

abbrev pairIso (X : P) :
    LeanK6.Simple.Iso (img be hbe (General.F K E) (J X)) (U X) :=
  centerIso be hbe hse _

local notation "I" => pairIso b hb hs be hbe he hse

def pairMap (X Y : P) : Pair.Space X Y ≃ₗ[K] (J X ⟶ J Y) :=
  ((TensorProduct.congr (coordinates (B X.left) (B Y.left))
    (coordinates (B X.right) (B Y.right))).trans
      (separate b hb hs he _ _ _ _)).trans (coordinates (I X) (I Y)).symm

local notation "M" => pairMap b hb hs be hbe he hse

theorem pairMap_pure {X Y : P}
    (a : X.left ⟶ Y.left) (d : X.right ⟶ Y.right) :
    val (I X) (I Y) (M X Y (a ⊗ₜ[K] d)) =
      val (B X.left) (B Y.left) a ⊗ₖ val (B X.right) (B Y.right) d := by
  rw [← coordinates_apply]
  simp only [pairMap,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul,separate_tmul,coordinates_apply]

theorem pairMap_id (X : P) :
    M X X ((𝟙 X.left) ⊗ₜ[K] (𝟙 X.right)) = 𝟙 (J X) := by
  apply val_ext (I X) (I X)
  rw [pairMap_pure,val_id,val_id,val_id]
  exact Matrix.one_kronecker_one

theorem pairMap_comp (X Y Z : P) (f : Pair.Space X Y) (g : Pair.Space Y Z) :
    M X Z (Pair.compose X Y Z f g) = M X Y f ≫ M Y Z g := by
  induction f using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,LinearMap.add_apply,map_add,hu,hv,map_add,Preadditive.add_comp]
  | tmul a d =>
    induction g using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,Preadditive.comp_add]
    | tmul c e =>
      apply val_ext (I X) (I Z)
      rw [Pair.compose_pure,pairMap_pure,val_comp _ (I Y),pairMap_pure,pairMap_pure,
        val_comp _ (B Y.left),val_comp _ (B Y.right),Matrix.mul_kronecker_mul]

def pairs : P ⥤ 𝓛 where
  obj := J
  map {X Y} := M X Y
  map_id := pairMap_id b hb hs be hbe he hse
  map_comp {X Y Z} := pairMap_comp b hb hs be hbe he hse X Y Z

local notation "G" => pairs b hb hs be hbe he hse

instance : (G).Full where
  map_surjective {X Y} := (M X Y).surjective

instance : (G).Faithful where
  map_injective {X Y} := (M X Y).injective

instance : (G).Additive where
  map_add {X Y} {f g} := (M X Y).map_add f g

instance : (G).Linear K where
  map_smul {X Y} f r := (M X Y).map_smul r f

theorem forget_pairMap {X Y : P} (a : X.left ⟶ Y.left) (d : X.right ⟶ Y.right) :
    RepCat.mat ((G).map (X := X) (Y := Y) (a ⊗ₜ[K] d)).f =
      RepCat.mat a.f ⊗ₖ RepCat.mat d.f := by
  have e := pairMap_pure b hb hs be hbe he hse (X := X) (Y := Y) a d
  simp only [val,pairIso,General.centerIso,frame,LeanK6.Simple.Iso.refl,
    Matrix.one_mul,Matrix.mul_one] at e
  exact e

theorem forget_pairObj (X : P) (i j : ι) :
    ((G).obj X).1.ρ (be (i,j)) = X.left.1.ρ (b i) ⊗ₖ X.right.1.ρ (b j) :=
  Block.basis_entry be hbe (U X).R (i,j)

theorem letter_center (X : Letter.{0} t (read b)) :
    letterOf b hb (center b hb hs X) = X := by
  have same {V : Type} [Fintype V] [DecidableEq V] {R R' : Action t K V}
      {A A' : Coaction (read b) V} {v : CompatibleActionCoaction R A} {v' : CompatibleActionCoaction R' A'}
      (hR : R.mat = R'.mat) (hA : A.mat = A'.mat) :
      (⟨V,R,A,v⟩ : Letter.{0} t (read b)) = ⟨V,R',A',v'⟩ := by
    cases R; cases R'; cases A; cases A'
    cases hR; cases hA; rfl
  exact same (congrArg Action.mat (rep_act b hb X.R)) (funext (center_co b hb hs X))

def tilePair (X : Tile b hb) : P := ⟨center b hb hs X.L,center b hb hs X.R⟩

theorem tileLetter (X : Tile b hb) : U (tilePair b hb hs X) = X.out hs he :=
  congrArg₂ (exterior b hb hs he) (letter_center b hb hs X.L) (letter_center b hb hs X.R)

def tileIso (X : Tile b hb) :
    LeanK6.Simple.Iso (img be hbe (General.F K E) ((G).obj (tilePair b hb hs X)))
      (X.out hs he) := by
  rw [← tileLetter b hb hs be he X]
  exact I (tilePair b hb hs X)

variable [HasFiniteBiproducts (Center (RepCat K E))]
  (Z : Center (RepCat K E)) (S : Cover hb hs he (img be hbe (General.F K E) Z))

def decomposition : Mat_ P := ⟨S.I,fun i => tilePair b hb hs (S.tile i)⟩

def splitAux (D : S.I → 𝓛)
    (y : ∀ i, LeanK6.Simple.Iso (img be hbe (General.F K E) (D i)) (S.Port i)) :
    (⨁ D) ≅ Z := by
  let x := LeanK6.Simple.Iso.refl (img be hbe (General.F K E) Z)
  let inc : ∀ i, D i ⟶ Z := fun i => fromMat (y i) x ⟨_,S.inc_mem i⟩
  let proj : ∀ i, Z ⟶ D i := fun i => fromMat x (y i) ⟨_,S.proj_mem i⟩
  refine sumIso D Z inc proj ?_ ?_ ?_
  · intro i
    apply val_ext (y i) (y i)
    dsimp only [inc,proj]
    rw [val_comp _ x,val_fromMat,val_fromMat,val_id]
    exact S.split i
  · intro i j e
    apply val_ext (y i) (y j)
    dsimp only [inc,proj]
    rw [val_comp _ x,val_fromMat,val_fromMat,val_zero]
    exact S.off j i e.symm
  · apply val_ext x x
    rw [val_sum,val_id]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) S.total
    dsimp only [inc,proj]
    rw [val_comp _ (y i),val_fromMat,val_fromMat]

def splitIso : (Mat_.lift G).obj (decomposition b hb hs be hbe he Z S) ≅ Z :=
  splitAux b hb hs be hbe he Z S (fun i => (G).obj (tilePair b hb hs (S.tile i)))
    (fun i => tileIso b hb hs be hbe he hse (S.tile i))

end

open LeanK6.Ultra

section
variable {p : ℕ} [Fact p.Prime] {H E ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι (Local p) H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (ι × ι) (Local p) E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

def centerEquivalence :
    Mat_ (Pair (Local p) (Center (RepCat (Local p) H))) ≌ Center (RepCat (Local p) E) := by
  letI := finiteSums be hbe hse
  let functor := pairs b hb hs be hbe he hse
  haveI : (Mat_.lift functor).IsEquivalence := {
    faithful := lift_faithful functor
    full := lift_full functor
    essSurj := ⟨fun Z => by
      obtain ⟨S⟩ := Cover.cover_exists (hb := hb) (hs := hs) (he := he)
        be hbe hse (img be hbe (General.F (Local p) E) Z)
      exact ⟨_,⟨splitIso b hb hs be hbe he hse Z S⟩⟩⟩ }
  exact (Mat_.lift functor).asEquivalence

end
end LeanK6.Divisibility.ProductCenter
end
