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

public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedFamily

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

namespace ClosedChange

variable {R S : CommRingCat} (I : Ideal R) (g : R ⟶ S)

abbrev quo (I : Ideal R) := CommRingCat.ofHom (Ideal.Quotient.mk I)

abbrev descend := CommRingCat.ofHom (Ideal.quotientMap (I.map g.hom) g.hom
  (show I ≤ (I.map g.hom).comap g.hom from Ideal.le_comap_map))

theorem in_kernel (c : PushoutCocone (quo I) g) :
    I.map g.hom ≤ RingHom.ker c.inr.hom := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change c.inr (g a) = 0
  have h : c.inl (Ideal.Quotient.mk I a) = c.inr (g a) :=
    congrArg (fun k : R ⟶ c.pt => k a) c.condition
  rw [← h,Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]

def factor (c : PushoutCocone (quo I) g) :
    CommRingCat.of (S ⧸ I.map g.hom) ⟶ c.pt :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ c.inr.hom (fun _ h => in_kernel I g c h))

theorem pushout : IsPushout (quo I) g (descend I g) (quo (I.map g.hom)) := by
  refine ⟨⟨rfl⟩,⟨PushoutCocone.IsColimit.mk _ (factor I g) ?_ ?_ ?_⟩⟩
  · intro c
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I) x
    exact congrArg (fun k : R ⟶ c.pt => k a) c.condition.symm
  · intro c
    rfl
  · intro c y _ e
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I.map g.hom) x
    exact congrArg (fun k : S ⟶ c.pt => k a) e

end ClosedChange

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
