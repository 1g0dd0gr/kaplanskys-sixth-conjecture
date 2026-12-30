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

public import LeanK6.Moduli.UniversalCurve.Deformations.SocleStalk
public import LeanK6.Moduli.UniversalCurve.Deformations.SocleCover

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


namespace Models
open AlgebraicGeometry Windows

namespace Socle

variable {m : ℕ} {X : Site} [IsLocalRing X.unop]
variable (hm : 2 ≤ m) (d : Data m X.unop)

theorem coordinate {T : Tree m} (h : d.Fits T) (q : Slot T)
    (x : PrimeSpectrum (Coordinate hm h q))
    (hx : (send (RelativeChart.foot hm h q)).left x = IsLocalRing.closedPoint X.unop)
    (s : At (send (RelativeChart.foot hm h q)).left x) : Common X.unop := by
  let B := Coordinate hm h q
  let f := CommRingCat.ofHom (algebraMap X.unop B)
  let L := (Spec (CommRingCat.of B)).presheaf.stalk x
  let l : B →+* L := (StructureSheaf.toStalk B x).hom
  have k : At (Spec.map f) x := s
  have : IsLocalRing L := inferInstanceAs (IsLocalRing ((Spec (CommRingCat.of B)).presheaf.stalk x))
  exact chart hm h q (φ:=l) (fractions B x) (reflects f x hx) ((spec_iff f x).mp k)

theorem model (z : (FamilyOf.curve hm d).left)
    (hz : (FamilyOf.π hm d).left z = IsLocalRing.closedPoint X.unop)
    (s : At (FamilyOf.π hm d).left z) : Common X.unop := by
  obtain ⟨T,h,q,x,rfl⟩ := cover hm d z hz
  apply coordinate hm d h q x
  · rw [← RelativeChart.base]
    exact hz
  rw [← RelativeChart.base]
  exact (open_iff (RelativeChart.ι hm h q).left (FamilyOf.π hm d).left x).mpr s

end Socle

theorem socle_of_model {m : ℕ} {X U : Site} [IsLocalRing X.unop]
    (hm : 2 ≤ m) (d : Data m X.unop) (a : space U ⟶ FamilyOf.curve hm d)
    (ha : IsOpenImmersion a.left) (f : U ⟶ X) (hf : a ≫ FamilyOf.π hm d = send f)
    (u : U.unop) (x : PrimeSpectrum U.unop)
    (hx : PrimeSpectrum.comap f.unop.hom.toRingHom x = IsLocalRing.closedPoint X.unop)
    (hu : ∀ b : U.unop, b ∉ x.asIdeal → b * u ≠ 0)
    (div : ∀ r : X.unop, r ≠ 0 → f.unop.hom r ∣ u) :
    ∃ β : X.unop, β ≠ 0 ∧ ∀ r : X.unop, r ≠ 0 → r ∣ β := by
  apply Socle.model hm d (a.left x)
  · change (a ≫ FamilyOf.π hm d).left x = _
    rw [hf]
    exact hx
  apply (Socle.open_iff a.left (FamilyOf.π hm d).left x).mp
  change Socle.At (a ≫ FamilyOf.π hm d).left x
  rw [hf]
  exact Socle.germ (CommRingCat.ofHom f.unop.hom.toRingHom) x u hu div

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
