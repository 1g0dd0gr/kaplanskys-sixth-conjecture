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

public import LeanK6.Moduli.RootStacks.Equations.ArrowRing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable {U : Tree m} [Fact (2 ≤ m)]

namespace ArrowPoint

def Represents (a : ArrowPoint T U r R) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra ℂ S],
    Function.Bijective (fun f : R →ₐ[ℂ] S => push f a)

namespace Represents

variable {a : ArrowPoint T U r R} {b : ArrowPoint T U r S}

def points (h : a.Represents) (S : Type) [CommRing S] [Algebra ℂ S] :
    (R →ₐ[ℂ] S) ≃ ArrowPoint T U r S := Equiv.ofBijective _ (h S)

theorem unique (h : a.Represents) {f g : R →ₐ[ℂ] S} (e : push f a = push g a) : f = g :=
  (h S).1 e

theorem inverse (h : a.Represents) : a.inverse.Represents := by
  intro B _ _
  constructor
  · intro f g e
    dsimp only at e
    rw [← inverse_push,← inverse_push] at e
    apply h.unique
    simpa only [inverse_inverse] using congrArg ArrowPoint.inverse e
  · intro p
    obtain ⟨f,e⟩ := (h B).2 p.inverse
    exact ⟨f,(inverse_push f a).symm.trans ((congrArg ArrowPoint.inverse e).trans p.inverse_inverse)⟩

theorem transfer (h : a.Represents) (e : R ≃ₐ[ℂ] S) : (push e.toAlgHom a).Represents := by
  intro B _ _
  constructor
  · intro f g eq
    have v : f.comp e.toAlgHom = g.comp e.toAlgHom := h.unique (by
      rw [← push_comp,← push_comp]; exact eq)
    exact AlgHom.ext fun z => by
      obtain ⟨x,rfl⟩ := e.surjective z
      exact DFunLike.congr_fun v x
  · intro p
    obtain ⟨f,ef⟩ := (h B).2 p
    exact ⟨f.comp e.symm.toAlgHom,by
      dsimp only
      rw [push_comp,show (f.comp e.symm.toAlgHom).comp e.toAlgHom = f from
        AlgHom.ext fun x => congrArg f (e.symm_apply_apply x)]
      exact ef⟩

theorem compare (h : a.Represents) (k : b.Represents) :
    ∃ f : R →ₐ[ℂ] S, Function.Bijective f ∧ push f a = b := by
  obtain ⟨f,ef⟩ := (h S).2 b
  obtain ⟨g,eg⟩ := (k R).2 a
  change push f a = b at ef
  change push g b = a at eg
  have gf : g.comp f = AlgHom.id ℂ R := h.unique (by rw [← push_comp,ef,eg,push_refl])
  have fg : f.comp g = AlgHom.id ℂ S := k.unique (by rw [← push_comp,eg,ef,push_refl])
  exact ⟨f,⟨Function.LeftInverse.injective (g := g) (fun y => DFunLike.congr_fun gf y),
    fun x => ⟨g x,DFunLike.congr_fun fg x⟩⟩,ef⟩

variable [NeZero r]

theorem principal (B : Slice.Restriction T U r) (E : Slice.Restriction.Extension B) :
    (B.universalArrow E).Represents := fun S => (B.homEquiv E S).bijective

theorem source_etale (h : a.Represents) : a.source.eval.toRingHom.Etale := by
  let B : Slice.Restriction T U r := away (Slice.openDenom T U r)
  let E : Slice.Restriction.Extension B := AdjoiningRoots.cover r (B.labels)
  obtain ⟨f,u,e⟩ := (principal B E).compare h
  rw [← e]
  change ((B.universalArrow E).source.push f.toRingHom).eval.toRingHom.Etale
  rw [Slice.eval_push]
  exact RingHom.Etale.stableUnderComposition _ _ (B.source_etale E) (RingHom.Etale.of_bijective u)

theorem target_etale (h : a.Represents) : a.target.eval.toRingHom.Etale := h.inverse.source_etale

theorem affine (T U : Tree m) (r : ℕ) [NeZero r] :
    ∃ A : Affine, ∃ a : ArrowPoint T U r A.Coord, a.Represents := by
  let B : Slice.Restriction T U r := away (Slice.openDenom T U r)
  let E : Slice.Restriction.Extension B := AdjoiningRoots.cover r (B.labels)
  have : Algebra.FiniteType ℂ E.A :=
    Affine.finiteType_of_etale (S := chart T r) (B.universalArrow E).source.eval
      (B.source_etale E)
  obtain ⟨A,⟨e⟩⟩ := Affine.exists_coordEquiv E.A
  exact ⟨A,_,(principal B E).transfer e⟩

end Represents

end ArrowPoint

end LeanK6.Divisibility.RootAlgebra
end
