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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteAtlas
public import LeanK6.Moduli.Stacks.EtaleCharts.Formal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine
set_option synthInstance.maxSize 7000

universe u v

variable {X : Space.{u,v}} {ι : Type} {c : ι → Diagonal X}
    {R : Type} [CommRing R] [Algebra ℂ R]

theorem IsAtlas.nilpotent (h : IsAtlas c) (π : R →ₐ[ℂ] ℂ)
    (hn : IsNilpotent (RingHom.ker π.toRingHom)) (x : X.fiber R) :
    ∃ i, ∃ a : (c i).U.Pt R, Nonempty ((c i).a.obj a ⟶ x) := by
  obtain ⟨W,s⟩ := h R x
  obtain ⟨i,q,hq,eq⟩ := s (RingHom.ker π.toRingHom) (RingHom.ker_isPrime _)
  have hft := RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp (W i).etale).2.2
  obtain ⟨φ,hφ⟩ := SiteCover.lift_character (W i).p hft π q hq eq
  have hπ : Function.Surjective π := fun z => ⟨algebraMap ℂ R z,π.commutes z⟩
  have he : (W i).p.toRingHom.FormallyEtale := by
    let := (W i).p.toRingHom.toAlgebra
    have : Algebra.Etale R (W i).T := (W i).etale
    exact Algebra.Etale.formallyEtale (R := R) (A := (W i).T)
  obtain ⟨g,⟨hg,_⟩,_⟩ := Formal.lift (W i).p he π hπ hn (AlgHom.id ℂ R) φ hφ.symm
  have f := (W i).liftAlong g
  rw [hg] at f
  exact ⟨i,Affine.push g (W i).z,⟨f ≫ (X.unit R).app x⟩⟩

theorem IsAtlas.complex (h : IsAtlas c) (x : X.fiber ℂ) :
    ∃ i, ∃ a : (c i).U.C, Nonempty ((c i).a.obj a ⟶ x) := by
  apply h.nilpotent (AlgHom.id ℂ ℂ) _ x
  have he : RingHom.ker (AlgHom.id ℂ ℂ).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  rw [he]
  exact ⟨1,pow_one _⟩

theorem IsAtlas.dual (h : IsAtlas c) (x : X.fiber (DualNumber ℂ)) :
    ∃ i, ∃ a : (c i).U.Pt (DualNumber ℂ), Nonempty ((c i).a.obj a ⟶ x) :=
  h.nilpotent Formal.π Formal.nilpotent x

end LeanK6.Divisibility.Algebraic.Fibered
end
