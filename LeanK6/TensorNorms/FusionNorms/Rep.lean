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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Rep
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The monoidal category C = Rep(H)

An object is a finite-dimensional representation of the Hopf algebra H in coordinates, that is,
an algebra homomorphism ρ : H → Mat_V(L) for a finite set V. A morphism X → Y is a matrix f with
ρ_Y(h) f = f ρ_X(h). The tensor product is given by the comultiplication, and the unit object by
the counit. The Drinfeld centre Z(C) is `CategoryTheory.Center (RepCat L H)` of Mathlib.
-/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix
open LeanK6.IntegralTensors.RegularMeridian
open scoped Kronecker

/-- Finite-dimensional representations of H over L. -/
structure RepCat (L H : Type) [Field L] [Ring H] [HopfAlgebra L H] where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  ρ : H →ₐ[L] Matrix V V L

attribute [instance] RepCat.fin RepCat.dec

variable {L H : Type} [Field L] [Ring H] [HopfAlgebra L H]

namespace RepCat

instance : Category (RepCat L H) where
  Hom X Y := Rep.Maps X.ρ Y.ρ
  id X := ⟨1,Rep.identity X.ρ⟩
  comp {X Y Z} f g := ⟨g.val * f.val,Rep.comp X.ρ Y.ρ Z.ρ f.property g.property⟩
  id_comp f := Subtype.ext (Matrix.mul_one _)
  comp_id f := Subtype.ext (Matrix.one_mul _)
  assoc f g h := Subtype.ext (Matrix.mul_assoc _ _ _).symm

/-- The matrix of a morphism. -/
def mat {X Y : RepCat L H} (f : X ⟶ Y) : Matrix Y.V X.V L := f.val

theorem maps {X Y : RepCat L H} (f : X ⟶ Y) : Rep.Hom X.ρ Y.ρ (mat f) := f.property

def ofMat {X Y : RepCat L H} (f : Matrix Y.V X.V L) (h : Rep.Hom X.ρ Y.ρ f) : X ⟶ Y := ⟨f,h⟩

@[simp] theorem mat_ofMat {X Y : RepCat L H} (f : Matrix Y.V X.V L) (h : Rep.Hom X.ρ Y.ρ f) :
    mat (ofMat f h) = f := rfl

@[ext] theorem hom_ext {X Y : RepCat L H} {f g : X ⟶ Y} (h : mat f = mat g) : f = g :=
  Subtype.ext h

@[simp] theorem mat_id (X : RepCat L H) : mat (𝟙 X) = 1 := rfl
@[simp] theorem mat_comp {X Y Z : RepCat L H} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mat (f ≫ g) = mat g * mat f := rfl

instance : Preadditive (RepCat L H) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Rep.Maps X.ρ Y.ρ))
  add_comp _ _ _ f g h := Subtype.ext (Matrix.mul_add h.val f.val g.val)
  comp_add _ _ _ f g h := Subtype.ext (Matrix.add_mul g.val h.val f.val)

instance : Linear L (RepCat L H) where
  homModule X Y := inferInstanceAs (Module L (Rep.Maps X.ρ Y.ρ))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.mul_smul g.val r f.val)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.smul_mul r g.val f.val)

@[simp] theorem mat_add {X Y : RepCat L H} (f g : X ⟶ Y) : mat (f + g) = mat f + mat g := rfl
@[simp] theorem mat_smul {X Y : RepCat L H} (c : L) (f : X ⟶ Y) : mat (c • f) = c • mat f := rfl
@[simp] theorem mat_zero {X Y : RepCat L H} : mat (0 : X ⟶ Y) = 0 := rfl

theorem mat_sum {X Y : RepCat L H} {I : Type} (s : Finset I) (f : I → (X ⟶ Y)) :
    mat (∑ i ∈ s, f i) = ∑ i ∈ s, mat (f i) :=
  map_sum (AddMonoidHom.mk' (fun f : X ⟶ Y => mat f) mat_add) f s

/-- An isomorphism given by a bijection of the coordinates. -/
def permIso {X Y : RepCat L H} (e : X.V ≃ Y.V) (h : Rep.Hom X.ρ Y.ρ (Rep.shift L e)) : X ≅ Y where
  hom := ofMat (Rep.shift L e) h
  inv := ofMat (Rep.shift L e.symm) (Rep.invert _ _ _ h)
  hom_inv_id := hom_ext (Rep.shift_shift e)
  inv_hom_id := hom_ext (Rep.shift_shift e.symm)

theorem shift_mul_shift {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (e : X ≃ Y) (f : Y ≃ Z) : Rep.shift L f * Rep.shift L e = Rep.shift L (e.trans f) := by
  ext i j
  simp [Rep.shift,Matrix.mul_apply]

theorem shift_kron {X Y Z W : Type} [DecidableEq Y] [DecidableEq W] (e : X ≃ Y) (f : Z ≃ W) :
    Rep.shift L e ⊗ₖ Rep.shift L f = Rep.shift L (Equiv.prodCongr e f) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = e k <;> simp [Rep.shift,Prod.ext_iff,h]

theorem shift_refl (X : Type) [DecidableEq X] : Rep.shift L (Equiv.refl X) = 1 := by
  ext i j
  simp [Rep.shift,Matrix.one_apply]

theorem assoc_natural {X Y Z X' Y' Z' : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [DecidableEq X'] [DecidableEq Y'] [DecidableEq Z']
    (f : Matrix X' X L) (g : Matrix Y' Y L) (h : Matrix Z' Z L) :
    Rep.shift L (Equiv.prodAssoc X' Y' Z') * ((f ⊗ₖ g) ⊗ₖ h) =
      (f ⊗ₖ (g ⊗ₖ h)) * Rep.shift L (Equiv.prodAssoc X Y Z) := by
  ext ⟨i,j,k⟩ ⟨⟨a,b⟩,c⟩
  rw [Rep.shift_mul,Rep.mul_shift]
  simp [Matrix.kronecker_apply,mul_assoc]

theorem left_natural {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : Matrix Y X L) : Rep.shift L (Equiv.punitProd Y) * ((1 : Matrix Unit Unit L) ⊗ₖ f) =
      f * Rep.shift L (Equiv.punitProd X) := by
  ext i ⟨u,j⟩
  rw [Rep.shift_mul,Rep.mul_shift]
  simp [Matrix.kronecker_apply]

theorem right_natural {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : Matrix Y X L) : Rep.shift L (Equiv.prodPUnit Y) * (f ⊗ₖ (1 : Matrix Unit Unit L)) =
      f * Rep.shift L (Equiv.prodPUnit X) := by
  ext i ⟨j,u⟩
  rw [Rep.shift_mul,Rep.mul_shift]
  simp [Matrix.kronecker_apply]

instance : MonoidalCategoryStruct (RepCat L H) where
  tensorObj X Y := ⟨X.V × Y.V,Rep.pair X.ρ Y.ρ⟩
  whiskerLeft X {Y Z} f := ofMat (X := ⟨X.V × Y.V,Rep.pair X.ρ Y.ρ⟩)
    (Y := ⟨X.V × Z.V,Rep.pair X.ρ Z.ρ⟩) ((1 : Matrix X.V X.V L) ⊗ₖ mat f)
    (Rep.tensor_map X.ρ X.ρ Y.ρ Z.ρ (Rep.identity X.ρ) (maps f))
  whiskerRight {X Y} f Z := ofMat (X := ⟨X.V × Z.V,Rep.pair X.ρ Z.ρ⟩)
    (Y := ⟨Y.V × Z.V,Rep.pair Y.ρ Z.ρ⟩) (mat f ⊗ₖ (1 : Matrix Z.V Z.V L))
    (Rep.tensor_map X.ρ Y.ρ Z.ρ Z.ρ (maps f) (Rep.identity Z.ρ))
  tensorHom {X Y Z W} f g := ofMat (X := ⟨X.V × Z.V,Rep.pair X.ρ Z.ρ⟩)
    (Y := ⟨Y.V × W.V,Rep.pair Y.ρ W.ρ⟩) (mat f ⊗ₖ mat g)
    (Rep.tensor_map X.ρ Y.ρ Z.ρ W.ρ (maps f) (maps g))
  tensorUnit := ⟨Unit,Rep.unit L H⟩
  associator X Y Z := permIso (X := ⟨(X.V × Y.V) × Z.V,Rep.pair (Rep.pair X.ρ Y.ρ) Z.ρ⟩)
    (Y := ⟨X.V × Y.V × Z.V,Rep.pair X.ρ (Rep.pair Y.ρ Z.ρ)⟩)
    (Equiv.prodAssoc X.V Y.V Z.V) (Rep.assoc X.ρ Y.ρ Z.ρ)
  leftUnitor X := permIso (X := ⟨Unit × X.V,Rep.pair (Rep.unit L H) X.ρ⟩)
    (Equiv.punitProd X.V) (Rep.left X.ρ)
  rightUnitor X := permIso (X := ⟨X.V × Unit,Rep.pair X.ρ (Rep.unit L H)⟩)
    (Equiv.prodPUnit X.V) (Rep.right X.ρ)

instance : MonoidalCategory (RepCat L H) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => hom_ext (by
      change (1 : Matrix X.V X.V L) ⊗ₖ (1 : Matrix Y.V Y.V L) = 1
      exact Matrix.one_kronecker_one))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext
      (Matrix.mul_kronecker_mul (mat g₁) (mat f₁) (mat g₂) (mat f₂)).symm)
    (associator_naturality := fun f g h => hom_ext (assoc_natural (mat f) (mat g) (mat h)))
    (leftUnitor_naturality := fun f => hom_ext (left_natural (mat f)))
    (rightUnitor_naturality := fun f => hom_ext (right_natural (mat f)))
    (pentagon := fun W X Y Z => hom_ext (by
      change ((1 : Matrix W.V W.V L) ⊗ₖ Rep.shift L (Equiv.prodAssoc X.V Y.V Z.V)) *
        Rep.shift L (Equiv.prodAssoc W.V (X.V × Y.V) Z.V) *
          (Rep.shift L (Equiv.prodAssoc W.V X.V Y.V) ⊗ₖ (1 : Matrix Z.V Z.V L)) =
        Rep.shift L (Equiv.prodAssoc W.V X.V (Y.V × Z.V)) *
          Rep.shift L (Equiv.prodAssoc (W.V × X.V) Y.V Z.V)
      rw [← shift_refl,← shift_refl,shift_kron,shift_kron,shift_mul_shift,shift_mul_shift,
        shift_mul_shift]
      rfl))
    (triangle := fun X Y => hom_ext (by
      change ((1 : Matrix X.V X.V L) ⊗ₖ Rep.shift L (Equiv.punitProd Y.V)) *
        Rep.shift L (Equiv.prodAssoc X.V Unit Y.V) =
          Rep.shift L (Equiv.prodPUnit X.V) ⊗ₖ (1 : Matrix Y.V Y.V L)
      rw [← shift_refl,← shift_refl,shift_kron,shift_kron,shift_mul_shift]
      rfl))

section
variable {X Y Z W : RepCat L H}
theorem tensor_V : (X ⊗ Y).V = (X.V × Y.V) := rfl
theorem tensor_ρ : (X ⊗ Y).ρ = Rep.pair X.ρ Y.ρ := rfl
theorem mat_tensor (f : X ⟶ Y) (g : Z ⟶ W) : mat (f ⊗ₘ g) = mat f ⊗ₖ mat g := rfl
theorem mat_whiskerLeft (f : X ⟶ Y) : mat (Z ◁ f) = (1 : Matrix Z.V Z.V L) ⊗ₖ mat f := rfl
theorem mat_whiskerRight (f : X ⟶ Y) : mat (f ▷ Z) = mat f ⊗ₖ (1 : Matrix Z.V Z.V L) := rfl
theorem mat_assoc : mat (α_ X Y Z).hom = Rep.shift L (Equiv.prodAssoc X.V Y.V Z.V) := rfl
theorem mat_assoc_inv : mat (α_ X Y Z).inv = Rep.shift L (Equiv.prodAssoc X.V Y.V Z.V).symm := rfl
theorem mat_left : mat (λ_ X).hom = Rep.shift L (Equiv.punitProd X.V) := rfl
theorem mat_left_inv : mat (λ_ X).inv = Rep.shift L (Equiv.punitProd X.V).symm := rfl
theorem mat_right : mat (ρ_ X).hom = Rep.shift L (Equiv.prodPUnit X.V) := rfl
theorem mat_right_inv : mat (ρ_ X).inv = Rep.shift L (Equiv.prodPUnit X.V).symm := rfl
end
end RepCat
end LeanK6.Statements.Fusion
