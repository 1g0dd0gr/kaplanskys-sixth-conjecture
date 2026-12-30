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

public import LeanK6.Moduli.Stacks.StackMaps.RepresentableMaps
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.FinitePresentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3400

namespace LeanK6.Divisibility.Algebraic
open Affine

variable {S W : Affine}

def Regular.ofCoord (f : S.Coord →ₐ[ℂ] W.Coord) : Regular W S :=
  (NaturalMap.ofPoint (push f S.universal)).regular

theorem Regular.ofCoord_app {K : Type} [CommRing K] [Algebra ℂ K]
    (f : S.Coord →ₐ[ℂ] W.Coord) (w : W.Pt K) :
    (Regular.ofCoord f).app w = push ((evaluate w).comp f) S.universal :=
  NaturalMap.regular_app _ _

@[simp] theorem Regular.pullCoord_ofCoord (f : S.Coord →ₐ[ℂ] W.Coord) :
    (Regular.ofCoord f).pullCoord = f := by
  rw [Regular.pullCoord,Regular.ofCoord,NaturalMap.regular_app,NaturalMap.ofPoint_universal]
  exact coord_ext (push_evaluate _)

theorem Regular.exists_pullCoord (f : S.Coord →ₐ[ℂ] W.Coord) :
    ∃ p : Regular W S, p.pullCoord = f :=
  ⟨Regular.ofCoord f,Regular.pullCoord_ofCoord f⟩

theorem Regular.exists_app_universal (y : S.Pt W.Coord) :
    ∃ g : Regular W S, g.app W.universal = y :=
  ⟨(NaturalMap.ofPoint y).regular,
    (NaturalMap.regular_app _ _).trans (NaturalMap.ofPoint_universal y)⟩

theorem Affine.exists_coordEquiv (T : Type) [CommRing T] [Algebra ℂ T]
    [Algebra.FiniteType ℂ T] : ∃ W : Affine, Nonempty (T ≃ₐ[ℂ] W.Coord) := by
  have : Algebra.FinitePresentation ℂ T :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n,f,hf,hker⟩ := Algebra.FinitePresentation.out (R := ℂ) (A := T)
  obtain ⟨m,r,hr⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hker
  let X : Affine := {I := Fin n, J := Fin m, eqn := r}
  have he : X.relations = RingHom.ker f.toRingHom := hr
  exact ⟨X,⟨(Ideal.quotientKerAlgEquivOfSurjective hf).symm.trans
    (Ideal.quotientEquivAlgOfEq ℂ he.symm)⟩⟩

variable {T : Type} [CommRing T] [Algebra ℂ T]

theorem Affine.finiteType_of_etale (f : S.Coord →ₐ[ℂ] T) (hf : f.toRingHom.Etale) :
    Algebra.FiniteType ℂ T := by
  have hft := RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).2.2
  apply RingHom.finiteType_algebraMap.mp
  rw [← f.comp_algebraMap]
  exact hft.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem Affine.exists_etale_presentation (f : S.Coord →ₐ[ℂ] T) (hf : f.toRingHom.Etale) :
    ∃ (W : Affine) (e : T ≃ₐ[ℂ] W.Coord) (p : Regular W S),
      p.pullCoord = e.toAlgHom.comp f ∧ p.pullCoord.toRingHom.Etale := by
  have := Affine.finiteType_of_etale f hf
  obtain ⟨W,⟨e⟩⟩ := Affine.exists_coordEquiv T
  obtain ⟨p,hp⟩ := Regular.exists_pullCoord (e.toAlgHom.comp f)
  refine ⟨W,e,p,hp,?_⟩
  rw [hp]
  exact RingHom.Etale.stableUnderComposition f.toRingHom e.toAlgHom.toRingHom hf
    (RingHom.Etale.of_bijective e.bijective)

theorem Affine.prime_of_presentation {f : S.Coord →ₐ[ℂ] T}
    (e : T ≃ₐ[ℂ] W.Coord) (p : Regular W S) (hp : p.pullCoord = e.toAlgHom.comp f)
    {q : Ideal T} (hq : q.IsPrime) :
    ∃ r : Ideal W.Coord, r.IsPrime ∧ r.comap p.pullCoord.toRingHom = q.comap f.toRingHom := by
  let g := e.symm.toAlgHom.toRingHom
  refine ⟨q.comap g,Ideal.comap_isPrime q g,?_⟩
  rw [Ideal.comap_comap,hp]
  have he : g.comp (e.toAlgHom.comp f).toRingHom = f.toRingHom :=
    RingHom.ext fun a => e.symm_apply_apply (f a)
  rw [he]

end LeanK6.Divisibility.Algebraic
end
