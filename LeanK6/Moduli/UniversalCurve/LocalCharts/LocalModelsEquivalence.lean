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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsUniversal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace LocalModels

variable {m : ℕ} {hm : 2 ≤ m} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {E F : SchemeOver} {u : D ⟶ B} {v : E ⟶ B}

namespace OrdinaryFamily

variable {U V W : OrdinaryFamily hm} (rigid : ProjectionUnique hm)

def equivalence : OrdinaryFamily hm ≌ Over (M m) where
  functor := read rigid
  inverse := restore rigid
  unitIso := NatIso.ofComponents (fun U => unit rigid U) (by
    intro U V g
    apply unique rigid
    exact (Category.comp_id (Map.base g)).trans (Category.id_comp (Map.base g)).symm)
  counitIso := NatIso.ofComponents (fun x => counit rigid x) (by
    intro x y g
    apply Over.OverMorphism.ext
    exact (Category.comp_id g.left).trans (Category.id_comp g.left).symm)
  functor_unitIso_comp U := by
    apply Over.OverMorphism.ext
    exact Category.id_comp (𝟙 _)

theorem equivalence_base : (equivalence rigid).functor ⋙ Over.forget (M m) = toBase hm := rfl

theorem restore_base : (equivalence rigid).inverse ⋙ toBase hm = Over.forget (M m) := rfl

include rigid in
theorem stable (U : OrdinaryFamily hm) : StableFamily hm U.projection U.markings :=
  U.covered.stable rigid

theorem universal_pull (x : Over (M m)) :
    ((equivalence rigid).inverse.obj x).projection = Pull.π hm x.hom ∧
    ((equivalence rigid).inverse.obj x).markings = Pull.mark hm x.hom :=
  ⟨rfl,rfl⟩

end OrdinaryFamily

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
