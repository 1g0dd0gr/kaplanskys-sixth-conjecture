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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalPairing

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
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MonoidalOpposite

namespace Pairing
variable {k : Type} [Field k] {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalCategory D]
  {F : Pair k C ⥤ D} [F.Full] [F.Faithful]
  (u : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X.reversed Y)) (e : 𝟙_ D ≅ F.obj Pair.one)

local notation "P" => Pair k C
local notation "W" => pairing k C

abbrev reversed : Constraints F := ⟨Pair.reversed, Pair.one, u, e⟩

local notation "q" => reversed u e

section
variable (h : ∀ (X X' Y Y' : Pair k C) (a : X.left ⟶ X'.left) (d : X.right ⟶ X'.right)
    (f : Y.left ⟶ Y'.left) (g : Y.right ⟶ Y'.right),
    letI := (reversed u e).structureOn
    Pair.pure X X' a d ⊗ₘ Pair.pure Y Y' f g =
      Pair.pure (X.reversed Y) (X'.reversed Y') (a ⊗ₘ f) (g ⊗ₘ d))
  (a : ∀ X Y Z : Pair k C, letI := (reversed u e).structureOn
    (α_ X Y Z).hom =
      Pair.pure ((X.reversed Y).reversed Z) (X.reversed (Y.reversed Z))
        (α_ X.left Y.left Z.left).hom (α_ Z.right Y.right X.right).inv)
  (l : ∀ X : Pair k C, letI := (reversed u e).structureOn
    (λ_ X).hom = Pair.pure (Pair.one.reversed X) X (λ_ X.left).hom (ρ_ X.right).hom)
  (r : ∀ X : Pair k C, letI := (reversed u e).structureOn
    (ρ_ X).hom = Pair.pure (X.reversed Pair.one) X (ρ_ X.left).hom (λ_ X.right).hom)

include h in
theorem on_tensor {X X' Y Y' : C × Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI := (q).structureOn
    (W).map f ⊗ₘ (W).map g = (W).map (f ⊗ₘ g) :=
  h ((W).obj X) ((W).obj X') ((W).obj Y) ((W).obj Y')
    f.1 f.2.unmop g.1 g.2.unmop

@[instance_reducible]
def monoidal :
    letI := (q).structureOn
    (W).Monoidal := by
  letI := (q).structureOn
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    have h := on_tensor u e h f (𝟙 Z)
    rw [tensorHom_id, (W).map_id, tensorHom_id] at h
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  · intro X Y Z f
    have h := on_tensor u e h (𝟙 Z) f
    rw [id_tensorHom, (W).map_id, id_tensorHom] at h
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  · intro X Y Z
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact (a ((W).obj X) ((W).obj Y) ((W).obj Z)).symm
  · intro X
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
    exact l ((W).obj X)
  · intro X
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    exact r ((W).obj X)

end
end Pairing
end LeanK6.Divisibility.ProductCenter
end
