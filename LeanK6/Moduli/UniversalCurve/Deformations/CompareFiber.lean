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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberResidue
public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberDescent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {S T U X Y Z : Scheme.{u}}

variable (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (e : f ≫ q = p)

theorem descend_field {K L : Type u} [Field K] [Field L] (t : Spec (CommRingCat.of K) ⟶ S)
    (a : K →+* L)
    (h : IsIso (baseChange p q f e (Spec.map (CommRingCat.ofHom a) ≫ t))) :
    IsIso (baseChange p q f e t) := by
  let : Algebra K L := a.toAlgebra
  have c : a.FaithfullyFlat := (RingHom.faithfullyFlat_algebraMap_iff (R:=K) (S:=L)).mpr
    (inferInstance : Module.FaithfullyFlat K L)
  obtain ⟨_,_⟩ := (flat_and_surjective_SpecMap_iff (f:=CommRingCat.ofHom a)).mpr c
  exact descend p q f e t _ h

variable [Flat p] [LocallyOfFinitePresentation p] [IsProper p]
    [IsSeparated q] [LocallyOfFinitePresentation q]

theorem isIso_of_extensions
    (h : ∀ s : S, ∃ (L : Type u) (_ : Field L) (a : (S.residueField s) →+* L),
      IsIso (baseChange p q f e (Spec.map (CommRingCat.ofHom a) ≫ S.fromSpecResidueField s))) :
    IsIso f := by
  apply isIso_of_fibers p q f e
  intro s
  obtain ⟨L,_,a,u⟩ := h s
  exact descend_field p q f e _ a u

theorem isIso_of_geometric
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S),
      IsIso (baseChange p q f e t)) : IsIso f := by
  refine isIso_of_extensions p q f e fun s => ?_
  let L := AlgebraicClosure (S.residueField s)
  exact ⟨L,inferInstance,algebraMap (S.residueField s) L,h L _⟩

end LeanK6.Divisibility.RootRatios.CompareFiber
end
