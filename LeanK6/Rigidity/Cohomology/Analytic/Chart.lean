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

public import LeanK6.Rigidity.Cohomology.Analytic.Point

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Affine charts over ℂ on the set of complex points. A complex point
belongs to the image of the chart exactly when its underlying point
belongs to the scheme-theoretic open.
-/

noncomputable section

namespace AnalyticPoints
open AlgebraicGeometry CategoryTheory

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 93000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 4800

abbrev affine (A : Type) [CommRing A] := Spec (CommRingCat.of A)

abbrev base (A : Type) [CommRing A] [Algebra ℂ A] : affine A ⟶ affine ℂ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

theorem base_self : base ℂ = 𝟙 _ := by
  change Spec.map (𝟙 (CommRingCat.of ℂ)) = _
  rw [Spec.map_id]

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

abbrev affineMap (g : B →ₐ[ℂ] A) : affine A ⟶ affine B :=
  Spec.map (CommRingCat.ofHom g.toRingHom)

theorem affineMap_base (g : B →ₐ[ℂ] A) : affineMap g ≫ base B = base A := by
  have e : CommRingCat.ofHom (algebraMap ℂ B) ≫ CommRingCat.ofHom g.toRingHom =
      CommRingCat.ofHom (algebraMap ℂ A) := by
    ext c
    exact g.commutes c
  rw [affineMap, base, ← Spec.map_comp, e]

theorem affineMap_comp {T : Type} [CommRing T] [Algebra ℂ T]
    (g : B →ₐ[ℂ] A) (f : T →ₐ[ℂ] B) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := by
  unfold affineMap
  rw [← Spec.map_comp]
  rfl

theorem affineMap_injective : Function.Injective (affineMap (A := A) (B := B)) := by
  intro f g e
  have h : CommRingCat.ofHom f.toRingHom = CommRingCat.ofHom g.toRingHom :=
    Spec.map_injective e
  exact AlgHom.ext fun z => ConcreteCategory.congr_hom h z

theorem affineMap_surjective (f : affine A ⟶ affine B) (h : f ≫ base B = base A) :
    ∃ g : B →ₐ[ℂ] A, affineMap g = f := by
  let a := Spec.preimage f
  have e : CommRingCat.ofHom (algebraMap ℂ B) ≫ a = CommRingCat.ofHom (algebraMap ℂ A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map a = f from Spec.map_preimage _]
    exact h
  let g : B →ₐ[ℂ] A := { __ := a.hom, commutes' := fun c => ConcreteCategory.congr_hom e c }
  exact ⟨g, Spec.map_preimage _⟩

structure Chart {Z : Scheme.{0}} (π : Z ⟶ affine ℂ)
    (A : Type) [CommRing A] [Algebra ℂ A] where
  ι : affine A ⟶ Z
  immersion : IsOpenImmersion ι
  over : ι ≫ π = base A

namespace Chart

variable {Z : Scheme.{0}} {π : Z ⟶ affine ℂ} (C : Chart π A)

def param (x : A →ₐ[ℂ] ℂ) : Point π :=
  ⟨affineMap x ≫ C.ι, by rw [Category.assoc, C.over, affineMap_base, base_self]⟩

theorem param_injective : Function.Injective C.param := by
  intro x y h
  have := C.immersion
  exact affineMap_injective ((cancel_mono C.ι).mp (congrArg Subtype.val h))

theorem param_range (u : Point π) :
    u ∈ Set.range C.param ↔ u.val (IsLocalRing.closedPoint ℂ) ∈ Set.range C.ι := by
  have := C.immersion
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · intro h
    have r : Set.range u.val ⊆ Set.range C.ι := by
      rintro _ ⟨t, rfl⟩
      rwa [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    let g := IsOpenImmersion.lift C.ι u.val r
    have e : g ≫ C.ι = u.val := IsOpenImmersion.lift_fac _ _ _
    have hg : g ≫ base A = base ℂ := by
      rw [← C.over, ← Category.assoc, e, u.property, base_self]
    obtain ⟨x, hx⟩ := affineMap_surjective g hg
    exact ⟨x, Subtype.ext ((congrArg (· ≫ C.ι) hx).trans e)⟩

end Chart
end AnalyticPoints
