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
public import LeanK6.Divisibility.ProductCategories.Core

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode K (A := E)))

local notation "𝒞" => RepCat K H
local notation "𝒦" => Center (RepCat K H)
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "P" => Pair K 𝒦
local notation "L" => img b hb (General.F K H)
local notation "G" => pairs b hb hs be hbe he hse
local notation "U" => pairLetter b hb hs be he

def externalAction {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : Action t K V) (B : Action t K W) : Action (times t t) K (V × W) := by
  let T : Matrix V V K →ₗ[K] Matrix W W K →ₗ[K] Matrix (V × W) (V × W) K :=
    LinearMap.compr₂ (TensorProduct.mk K _ _) TensorHomCoordinates.coordEquiv.toLinearMap
  have h1 : T 1 1 = 1 := by
    change (1 : Matrix V V K) ⊗ₖ (1 : Matrix W W K) = _
    rw [Matrix.one_kronecker_one]
  have mul (a c : Matrix V V K) (d e : Matrix W W K) :
      T a d * T c e = T (a * c) (d * e) := (Matrix.mul_kronecker_mul a c d e).symm
  refine ⟨fun i => T (A.mat i.1) (B.mat i.2),?_,?_⟩
  · have eq := congrArg₂ (fun x y => T x y) A.unit B.unit
    simpa only [coupled,coupled_scalar,h1,times,Nat.cast_mul] using eq
  · intro i j
    rw [mul,A.mul,B.mul,coupled]
    simp only [coupled_scalar,times,Nat.cast_mul]

def outer (X : 𝓟) : 𝓔 :=
  rep be hbe (externalAction (toAct b hb X.left.ρ) (toAct b hb X.right.ρ))

local notation "R" => outer b hb be hbe

theorem outer_basis (X : 𝓟) (i j : ι) :
    (R X).ρ (be (i,j)) = X.left.ρ (b i) ⊗ₖ X.right.ρ (b j) :=
  Block.basis_entry be hbe _ (i,j)

theorem outer_criteria (X Y : 𝓟)
    (f : Matrix (Y.left.V × Y.right.V) (X.left.V × X.right.V) K) :
    f ∈ Rep.Maps (R X).ρ (R Y).ρ ↔
      f ∈ LinearMap.range (TensorHomCoordinates.embed (Rep.Maps X.left.ρ Y.left.ρ)
        (Rep.Maps X.right.ρ Y.right.ρ)) := by
  have h := TensorHomCoordinates.intertwines_iff f (toAct b hb X.left.ρ).mat (toAct b hb Y.left.ρ).mat
    (toAct b hb X.right.ρ).mat (toAct b hb Y.right.ρ).mat
    (fun i => (t.unitCoeff i : K)) (fun i => (t.unitCoeff i : K))
    (toAct b hb X.left.ρ).unit (toAct b hb Y.left.ρ).unit
    (toAct b hb X.right.ρ).unit (toAct b hb Y.right.ρ).unit
  rw [TensorHomCoordinates.mem_range]
  change Rep.Hom _ _ f ↔ _
  rw [← mem_arrows be hbe]
  unfold outer
  rw [rep_act,rep_act]
  constructor
  · intro k
    obtain ⟨l,r⟩ := h.mp (fun i j => k (i,j))
    exact ⟨fun i j => (mem_arrows b hb _ _ _).mp (l i j),
      fun i j => (mem_arrows b hb _ _ _).mp (r i j)⟩
  · rintro ⟨l,r⟩ ⟨i,j⟩
    exact h.mpr ⟨fun i j => (mem_arrows b hb _ _ _).mpr (l i j),
      fun i j => (mem_arrows b hb _ _ _).mpr (r i j)⟩ i j

def outerMap (X Y : 𝓟) : Pair.Space X Y ≃ₗ[K] (R X ⟶ R Y) :=
  (LinearEquiv.ofInjective _ (TensorHomCoordinates.embed_injective
    (Rep.Maps X.left.ρ Y.left.ρ) (Rep.Maps X.right.ρ Y.right.ρ))).trans
      (LinearEquiv.ofEq _ _ (Submodule.ext fun f => (outer_criteria b hb be hbe X Y f).symm))

local notation "T" => outerMap b hb be hbe

theorem outerMap_pure {X Y : 𝓟} (a : X.left ⟶ Y.left) (d : X.right ⟶ Y.right) :
    RepCat.mat (T X Y (a ⊗ₜ[K] d)) = RepCat.mat a ⊗ₖ RepCat.mat d :=
  TensorHomCoordinates.embed_pure (Rep.Maps X.left.ρ Y.left.ρ) (Rep.Maps X.right.ρ Y.right.ρ) a d

theorem outerMap_comp (X Y Z : 𝓟) (f : Pair.Space X Y) (g : Pair.Space Y Z) :
    T X Z (Pair.compose X Y Z f g) = T X Y f ≫ T Y Z g := by
  induction f using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,LinearMap.add_apply,map_add,hu,hv,map_add,Preadditive.add_comp]
  | tmul a d =>
    induction g using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,Preadditive.comp_add]
    | tmul c e =>
      apply RepCat.hom_ext
      simp only [Pair.compose_pure,outerMap_pure,RepCat.mat_comp,Matrix.mul_kronecker_mul]

def ordinary : 𝓟 ⥤ 𝓔 where
  obj := R
  map {X Y} := T X Y
  map_id X := by
    apply RepCat.hom_ext
    change RepCat.mat (T X X ((𝟙 X.left) ⊗ₜ[K] (𝟙 X.right))) = _
    rw [outerMap_pure,RepCat.mat_id,RepCat.mat_id,RepCat.mat_id]
    exact Matrix.one_kronecker_one
  map_comp {X Y Z} := outerMap_comp b hb be hbe X Y Z

local notation "O" => ordinary b hb be hbe

instance : (O).Full where
  map_surjective {X Y} := (T X Y).surjective

instance : (O).Faithful where
  map_injective {X Y} := (T X Y).injective

instance : (O).Additive where
  map_add {X Y} {f g} := (T X Y).map_add f g

instance : (O).Linear K where
  map_smul {X Y} f r := (T X Y).map_smul r f

section
variable (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]

def erase (X : Pair K (Center (RepCat K H))) : Pair K (RepCat K H) := ⟨X.left.1,X.right.1⟩

def eraseMap (X Y : Pair K (Center (RepCat K H))) :
    Pair.Space X Y →ₗ[K] Pair.Space (erase K H X) (erase K H Y) :=
  TensorProduct.map ((Center.forget (RepCat K H)).mapLinearMap K (X := X.left) (Y := Y.left))
    ((Center.forget (RepCat K H)).mapLinearMap K (X := X.right) (Y := Y.right))

theorem eraseMap_pure {X Y : Pair K (Center (RepCat K H))}
    (a : X.left ⟶ Y.left) (d : X.right ⟶ Y.right) :
    eraseMap K H X Y (a ⊗ₜ[K] d) = a.f ⊗ₜ[K] d.f :=
  TensorProduct.map_tmul _ _ _ _

def erasePairs : Pair K (Center (RepCat K H)) ⥤ Pair K (RepCat K H) where
  obj := erase K H
  map {X Y} := eraseMap K H X Y
  map_id X := eraseMap_pure K H (X := X) (Y := X) (𝟙 X.left) (𝟙 X.right)
  map_comp {X Y Z} f g := by
    change Pair.Space X Y at f
    change Pair.Space Y Z at g
    change eraseMap K H X Z (Pair.compose X Y Z f g) =
      Pair.compose _ _ _ (eraseMap K H X Y f) (eraseMap K H Y Z g)
    induction f using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]
    | tmul a d =>
      induction g using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,hu,hv]
      | tmul c e =>
        rw [Pair.compose_pure,eraseMap_pure,eraseMap_pure,eraseMap_pure]
        exact (Pair.compose_pure (X := erase K H X) (Y := erase K H Y)
          (Z := erase K H Z) a.f d.f c.f e.f).symm

instance : (erasePairs K H).Additive where
  map_add {X Y} {f g} := (eraseMap K H X Y).map_add f g

instance : (erasePairs K H).Linear K where
  map_smul {X Y} f r := (eraseMap K H X Y).map_smul r f

end

def forgetSquare :
    (G ⋙ Center.forget 𝓔) ≅ (erasePairs K H ⋙ O) := by
  refine NatIso.ofComponents (fun X => Iso.refl ((G).obj X).1) ?_
  intro X Y f
  refine (Category.comp_id ((G ⋙ Center.forget 𝓔).map f)).trans
    (Eq.trans ?_ (Category.id_comp ((erasePairs K H ⋙ O).map f)).symm)
  change Pair.Space X Y at f
  change ((G).map f).f = T (erase K H X) (erase K H Y) (eraseMap K H X Y f)
  induction f using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [map_add,map_add,Functor.map_add,← hu,← hv]
    rfl
  | tmul a d =>
    apply RepCat.hom_ext
    rw [forget_pairMap,eraseMap_pure]
    exact (outerMap_pure b hb be hbe (X := erase K H X) (Y := erase K H Y) a.f d.f).symm

end LeanK6.Divisibility.ProductCenter
end
