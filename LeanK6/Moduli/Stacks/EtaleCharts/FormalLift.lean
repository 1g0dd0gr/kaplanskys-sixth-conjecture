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

public import LeanK6.Moduli.Stacks.Properness.CoordinateRing
public import Mathlib.RingTheory.Etale.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200

namespace LeanK6.Divisibility.Algebraic

namespace Formal

variable {R S B C : Type} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ B] [Algebra ℂ C]

theorem lift (f : R →ₐ[ℂ] S) (hf : f.toRingHom.FormallyEtale)
    (π : B →ₐ[ℂ] C) (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π.toRingHom))
    (g : R →ₐ[ℂ] B) (h : S →ₐ[ℂ] C) (hc : π.comp g = h.comp f) :
    ∃! l : S →ₐ[ℂ] B, l.comp f = g ∧ π.comp l = h := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := (π.comp g).toRingHom.toAlgebra
  have : Algebra.FormallyEtale R S := hf
  have : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  let p : B →ₐ[R] C := {toRingHom := π.toRingHom,commutes' := fun _ => rfl}
  let u : S →ₐ[R] C :=
    {toRingHom := h.toRingHom,commutes' := fun r => (AlgHom.congr_fun hc r).symm}
  let w := Algebra.FormallySmooth.liftOfSurjective u p hπ hn
  have e : p.comp w = u := Algebra.FormallySmooth.comp_liftOfSurjective u p hπ hn
  refine ⟨w.restrictScalars ℂ,⟨AlgHom.ext fun r => w.commutes r,
    AlgHom.ext fun s => AlgHom.congr_fun e s⟩,?_⟩
  rintro l ⟨hl,he⟩
  let z : S →ₐ[R] B :=
    {toRingHom := l.toRingHom,commutes' := fun r => AlgHom.congr_fun hl r}
  have hz : z = w := by
    apply Algebra.FormallyUnramified.ext (RingHom.ker π.toRingHom) hn
    intro s
    apply Ideal.Quotient.eq.mpr
    apply RingHom.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    exact (AlgHom.congr_fun he s).trans (AlgHom.congr_fun e s).symm
  exact AlgHom.ext fun s => AlgHom.congr_fun hz s

end Formal

open Affine

variable {X Y : Affine} {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]

theorem Affine.evaluate_injective : Function.Injective (evaluate (X := X) (A := B)) :=
  fun x y h => (push_evaluate x).symm.trans
    ((congrArg (fun σ => push σ X.universal) h).trans (push_evaluate y))

theorem Affine.evaluate_push_universal (g : X.Coord →ₐ[ℂ] B) :
    evaluate (push g X.universal) = g :=
  coord_ext (push_evaluate _)

theorem Regular.existsUnique_lift (f : Regular X Y) (hf : f.pullCoord.toRingHom.FormallyEtale)
    (π : B →ₐ[ℂ] C) (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π.toRingHom))
    (x : X.Pt C) (y : Y.Pt B) (e : push π y = f.app x) :
    ∃! z : X.Pt B, f.app z = y ∧ push π z = x := by
  have eq : π.comp (evaluate y) = (evaluate x).comp f.pullCoord := by
    rw [comp_evaluate,e,f.evaluate_pullCoord]
  obtain ⟨w,⟨hw,h⟩,uniq⟩ := Formal.lift f.pullCoord hf π hπ hn (evaluate y) (evaluate x) eq
  refine ⟨push w X.universal,⟨evaluate_injective ?_,evaluate_injective ?_⟩,
    fun z hz => evaluate_injective ?_⟩
  · rw [← f.evaluate_pullCoord,evaluate_push_universal,hw]
  · rw [← comp_evaluate,evaluate_push_universal,h]
  · rw [evaluate_push_universal]
    exact uniq (evaluate z) ⟨(f.evaluate_pullCoord z).trans (congrArg evaluate hz.1),
      (comp_evaluate π z).trans (congrArg evaluate hz.2)⟩

end LeanK6.Divisibility.Algebraic
end
