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

public import LeanK6.Moduli.UniversalCurve.Deformations.SocleChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models.Socle

open AlgebraicGeometry

variable {R B L : CommRingCat.{0}} {P Q : Scheme.{0}}

theorem supported_map (f : R ⟶ B) (g : B ⟶ L) [IsIso g] (h : Supported f.hom) :
    Supported (f ≫ g).hom := by
  obtain ⟨b,hb,d⟩ := h
  refine ⟨g b,fun e => hb ((ConcreteCategory.bijective_of_isIso g).1
    (e.trans (map_zero g.hom).symm)),fun r n => ?_⟩
  exact map_dvd g.hom (d r n)

theorem supported_iso (f : R ⟶ B) (g : B ⟶ L) [IsIso g] :
    Supported (f ≫ g).hom ↔ Supported f.hom := by
  refine ⟨fun h => ?_,supported_map f g⟩
  have v := supported_map (f ≫ g) (inv g) h
  rwa [Category.assoc,IsIso.hom_inv_id,Category.comp_id] at v

def At (f : P ⟶ Spec R) (x : P) : Prop :=
  Supported (StructureSheaf.toStalk R (f x) ≫ f.stalkMap x).hom

theorem open_iff (a : P ⟶ Q) [ha : IsOpenImmersion a] (f : Q ⟶ Spec R) (x : P) :
    At (a ≫ f) x ↔ At f (a x) := by
  have : IsIso (a.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp ha).2 x
  unfold At
  rw [Scheme.Hom.stalkMap_comp,← Category.assoc]
  exact supported_iso _ _

theorem spec_iff (f : R ⟶ B) (x : PrimeSpectrum B) :
    At (Spec.map f) x ↔ Supported (f ≫ StructureSheaf.toStalk B x).hom := by
  change Supported (StructureSheaf.toStalk R (PrimeSpectrum.comap f.hom x) ≫
    (Spec.sheafedSpaceMap f).hom.stalkMap x).hom ↔ _
  rw [stalkMap_toStalk]

theorem fractions (B : Type) [CommRing B] (x : PrimeSpectrum B) :
    Fractions (StructureSheaf.toStalk B x).hom :=
  Fractions.localization (B:=(Spec.structureSheaf B).presheaf.stalk x) x.asIdeal.primeCompl

theorem germ (f : R ⟶ B) (x : PrimeSpectrum B) (u : B)
    (hu : ∀ b : B, b ∉ x.asIdeal → b * u ≠ 0)
    (d : ∀ r : R, r ≠ 0 → f r ∣ u) : At (Spec.map f) x := by
  apply (spec_iff f x).mpr
  let g := (StructureSheaf.toStalk B x).hom
  refine ⟨g u,?_,fun r hr => map_dvd g (d r hr)⟩
  intro e
  obtain ⟨b,h⟩ := IsLocalization.exists_of_eq
    (S:=(Spec.structureSheaf B).presheaf.stalk x) (M:=x.asIdeal.primeCompl)
    (show algebraMap B _ u = algebraMap B _ 0 from e.trans (map_zero g).symm)
  exact hu _ b.property (h.trans (mul_zero _))

theorem reflects [IsLocalRing R] (f : R ⟶ B) (x : PrimeSpectrum B)
    (hx : PrimeSpectrum.comap f.hom x = IsLocalRing.closedPoint R) (r : R)
    (u : IsUnit (StructureSheaf.toStalk B x (f r))) : IsUnit r := by
  have k : r ∉ (PrimeSpectrum.comap f.hom x).asIdeal :=
    (IsLocalization.AtPrime.isUnit_to_map_iff
      ((Spec.structureSheaf B).presheaf.stalk x) x.asIdeal _).mp u
  rw [hx] at k
  exact by_contra k

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
