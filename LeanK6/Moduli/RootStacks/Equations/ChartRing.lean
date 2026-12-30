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

public import LeanK6.Moduli.RootStacks.Equations.ArrowPoint
public import LeanK6.Moduli.Stacks.StacksOverSchemes.PresentAffine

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

namespace Slice

abbrev Ring (T : Tree m) (r : ℕ) := (chart T r).Coord

def universal (T : Tree m) (r : ℕ) : Slice T r (Ring T r) :=
  chartPoints T r _ (chart T r).universal

def eval (x : Slice T r R) : Ring T r →ₐ[ℂ] R :=
  Affine.evaluate ((chartPoints T r R).symm x)

theorem universal_eval (x : Slice T r R) :
    (universal T r).push x.eval.toRingHom = x := by
  rw [universal,← chart_natural,eval,Affine.push_evaluate,Equiv.apply_symm_apply]

theorem eval_push (x : Slice T r R) (φ : R →ₐ[ℂ] S) :
    (x.push φ.toRingHom).eval = φ.comp x.eval := by
  rw [eval,eval,Affine.comp_evaluate]
  exact congrArg Affine.evaluate ((chartPoints T r S).symm_apply_eq.mpr
    (by rw [chart_natural,Equiv.apply_symm_apply]))

theorem coord_ext {f g : Ring T r →ₐ[ℂ] R}
    (e : (universal T r).push f.toRingHom = (universal T r).push g.toRingHom) : f = g := by
  apply Affine.coord_ext
  apply (chartPoints T r R).injective
  rw [chart_natural,chart_natural]
  exact e

theorem eval_universal (T : Tree m) (r : ℕ) : (universal T r).eval = AlgHom.id ℂ _ :=
  coord_ext ((universal_eval _).trans rfl)

theorem eval_injective : Function.Injective (eval (T := T) (r := r) (R := R)) := by
  intro x y e
  rw [← x.universal_eval,e,y.universal_eval]

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem push_comp {A : Type} [CommRing A] (x : Slice T r R) (φ : R →+* S) (ψ : S →+* A) :
    (x.push φ).push ψ = x.push (ψ.comp φ) := rfl

def ringPoints (T : Tree m) (r : ℕ) (R : Type) [CommRing R] [Algebra ℂ R] :
    (Ring T r →ₐ[ℂ] R) ≃ Slice T r R where
  toFun f := (universal T r).push f.toRingHom
  invFun := eval
  left_inv f := by rw [eval_push,eval_universal]; rfl
  right_inv := universal_eval

end Slice

end LeanK6.Divisibility.RootAlgebra
end
