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
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import LeanK6.Divisibility.ProductCategories.Constraints

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 880000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 8000

variable {C D Z : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} Z]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory Z]

theorem transport_compatible {F G : C ⥤ D} [F.Monoidal] (i : F ≅ G) :
    letI := Functor.Monoidal.transport i
    NatTrans.IsMonoidal i.hom := by
  let := Functor.Monoidal.transport i
  constructor
  · exact (Functor.Monoidal.transport_ε i).symm
  · intro X Y
    rw [Functor.Monoidal.transport_μ i X Y,← Category.assoc,tensorHom_comp_tensorHom]
    simp

def comparison (e : D ≌ Z) (P : C ⥤ D) (F : C ⥤ Z) (a : P ⋙ e.functor ≅ F) :
    F ⋙ e.inverse ≅ P :=
  Functor.isoWhiskerRight a.symm e.inverse ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft P e.unitIso.symm ≪≫ P.rightUnitor

variable (e : D ≌ Z) (P : C ⥤ D) (F : C ⥤ Z) (a : P ⋙ e.functor ≅ F)

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory Z] in
theorem comparison_comp :
    a.hom =
      Functor.whiskerRight (comparison e P F a).inv e.functor ≫
      (Functor.associator F e.inverse e.functor).hom ≫
      Functor.whiskerLeft F e.counit ≫ F.rightUnitor.hom := by
  ext X
  simp [comparison]

section
variable [e.functor.Monoidal] [e.inverse.Monoidal] [F.Monoidal] [NatTrans.IsMonoidal e.counit]

@[instance_reducible]
def extension : P.Monoidal :=
  Functor.Monoidal.transport (comparison e P F a)

theorem extension_compatible :
    letI := extension e P F a
    NatTrans.IsMonoidal a.hom := by
  let := extension e P F a
  have : NatTrans.IsMonoidal (comparison e P F a).hom := transport_compatible _
  rw [comparison_comp e P F a]
  infer_instance

end

section
variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory Z]
  [e.inverse.Braided] [F.Braided]

@[instance_reducible]
def braidedExtension : P.Braided := by
  letI := extension e P F a
  have : NatTrans.IsMonoidal (comparison e P F a).hom := transport_compatible _
  letI := Functor.LaxBraided.ofNatIso (comparison e P F a)
  exact { }

end

section
variable {A : Type 1} [Category.{0} A] {G : A ⥤ D} [G.Full] [G.Faithful]
  (q : Constraints G) [BraidedCategory D]

@[instance_reducible]
def Constraints.mapBraided :
    letI := q.structureOn
    letI := q.braided
    G.Braided := by
  letI := q.structureOn
  letI := q.braided
  letI := q.monoidal
  refine { braided := ?_ }
  intro X Y
  rw [q.braid_map]
  change (q.μ X Y).hom ≫ _ = _ ≫ (q.μ Y X).hom
  simp

end

end LeanK6.Divisibility.ProductCenter
end
