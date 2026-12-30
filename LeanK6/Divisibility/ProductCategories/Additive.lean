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
public import LeanK6.Divisibility.ProductCategories.Extension
public import LeanK6.Divisibility.ProductCategories.RepDominance
public import LeanK6.Divisibility.ProductCategories.Crossing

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

namespace AdditiveProduct
open CategoryTheory.Monoidal
variable {D Z : Type 1} [Category.{0} D] [Category.{0} Z] [MonoidalCategory Z]
  (e : D ≌ Z)

@[instance_reducible]
def tensor : MonoidalCategory D := Monoidal.transport e.symm

@[instance_reducible]
def forward : letI := tensor e; e.functor.Monoidal :=
  inferInstanceAs (equivalenceTransported e.symm).inverse.Monoidal

@[instance_reducible]
def backward : letI := tensor e; e.inverse.Monoidal :=
  inferInstanceAs (equivalenceTransported e.symm).functor.Monoidal

theorem counit :
    letI := tensor e
    letI := forward e
    letI := backward e
    NatTrans.IsMonoidal e.counit :=
  inferInstanceAs (NatTrans.IsMonoidal (equivalenceTransported e.symm).unitIso.inv)

theorem unit :
    letI := tensor e
    letI := forward e
    letI := backward e
    NatTrans.IsMonoidal e.unit :=
  inferInstanceAs (NatTrans.IsMonoidal (equivalenceTransported e.symm).counitIso.inv)

section
variable [BraidedCategory Z]
@[instance_reducible]
def braiding : letI := tensor e; BraidedCategory D :=
  Transported.instBraidedCategory e.symm

@[instance_reducible]
def forwardBraided :
    letI := tensor e
    letI := braiding e
    e.functor.Braided :=
  inferInstanceAs (equivalenceTransported e.symm).inverse.Braided

@[instance_reducible]
def backwardBraided :
    letI := tensor e
    letI := braiding e
    e.inverse.Braided :=
  inferInstanceAs (equivalenceTransported e.symm).functor.Braided
end

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C]
  (P : C ⥤ D) (F : C ⥤ Z) (a : P ⋙ e.functor ≅ F)

section
variable [F.Monoidal]

@[instance_reducible]
def insert :
    letI := tensor e
    P.Monoidal :=
  letI := tensor e
  letI := backward e
  extension e P F a

theorem compatible :
    letI := tensor e
    letI := forward e
    letI := insert e P F a
    NatTrans.IsMonoidal a.hom := by
  let := tensor e
  let := forward e
  let := backward e
  have := counit e
  exact extension_compatible e P F a

end

section
variable [BraidedCategory C] [BraidedCategory Z] [F.Braided]

@[instance_reducible]
def braidedInsert :
    letI := tensor e
    letI := braiding e
    P.Braided :=
  letI := tensor e
  letI := braiding e
  letI := backwardBraided e
  braidedExtension e P F a
end
end AdditiveProduct

end LeanK6.Divisibility.ProductCenter
end
