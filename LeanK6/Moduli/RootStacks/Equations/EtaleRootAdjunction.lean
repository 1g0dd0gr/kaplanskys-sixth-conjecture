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

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Polynomial
open scoped Classical

namespace AdjoiningRoots

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]


theorem cast_unit (r : ℕ) [NeZero r] : IsUnit (r : R) := by
  have h : IsUnit (r : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne r))
  simpa only [map_natCast] using h.map (algebraMap ℂ R)

variable (r : ℕ) [NeZero r] (a : Rˣ)

def pair : StandardEtalePair R where
  f := X ^ r - C (a : R)
  monic_f := monic_X_pow_sub_C _ (NeZero.ne r)
  g := 1
  cond := by
    have hu : IsUnit (r : R[X]) := by
      simpa only [map_natCast] using (cast_unit (R := R) r).map (C : R →+* R[X])
    obtain ⟨c,hc⟩ := hu.exists_right_inv
    refine ⟨X * c * C (↑a⁻¹ : R),-C (↑a⁻¹ : R),0,?_⟩
    rw [derivative_sub,derivative_X_pow,derivative_C,sub_zero,pow_zero,map_natCast]
    calc
      _ = (r : R[X]) * c * (X ^ (r - 1) * X) * C (↑a⁻¹ : R) -
          X ^ r * C (↑a⁻¹ : R) + C (a : R) * C (↑a⁻¹ : R) := by ring
      _ = 1 := by
        rw [hc,one_mul,← pow_succ,Nat.sub_add_cancel (NeZero.pos r),sub_self,zero_add,← map_mul,
          Units.mul_inv,map_one]

abbrev Step := AdjoinRoot (pair r a).f

theorem stepEtale : Algebra.Etale R (Step r a) := by
  let P := pair r a
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk P.f 1)
    rw [map_one]; exact isUnit_one
  let e := IsLocalization.atUnit _ (Localization.Away (AdjoinRoot.mk P.f P.g)) _ hu
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars R))

theorem stepFinite : Module.Finite R (Step r a) := (pair r a).monic_f.finite_adjoinRoot

theorem stepFree : Module.Free R (Step r a) := (pair r a).monic_f.free_adjoinRoot

abbrev stepMap : R →ₐ[ℂ] Step r a := AdjoinRoot.ofAlgHom ℂ (pair r a).f

theorem step_etale : (stepMap r a).toRingHom.Etale :=
  RingHom.etale_algebraMap.mpr (stepEtale r a)

theorem step_finite : (stepMap r a).toRingHom.Finite :=
  RingHom.finite_algebraMap.mpr (stepFinite r a)

theorem step_injective : Function.Injective (stepMap r a) := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact fun _ _ _ => Subsingleton.elim _ _
  | inr h =>
    apply AdjoinRoot.of.injective_of_monic_of_degree_pos (pair r a).monic_f
    change 0 < ((X : R[X]) ^ r - C (a : R)).degree
    rw [degree_X_pow_sub_C (NeZero.pos r)]
    exact_mod_cast NeZero.pos r

theorem step_power :
    AdjoinRoot.root (pair r a).f ^ r = stepMap r a a := by
  have h := AdjoinRoot.eval₂_root (pair r a).f
  let f := AdjoinRoot.of (pair r a).f
  let x := AdjoinRoot.root (pair r a).f
  change eval₂ f x (X ^ r - C (a : R)) = 0 at h
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] at h
  exact h

def stepRoot : (Step r a)ˣ :=
  ((isUnit_pow_iff (NeZero.ne r)).mp
    (show IsUnit (AdjoinRoot.root (pair r a).f ^ r) by
      rw [step_power]; exact a.isUnit.map (stepMap r a))).unit

theorem step_universal (f : R →ₐ[ℂ] S) (x : Sˣ) (h : (x : S) ^ r = f a) :
    ∃ g : Step r a →ₐ[ℂ] S, g.comp (stepMap r a) = f ∧ g (stepRoot r a) = x := by
  have e : eval₂ f.toRingHom (x : S) (pair r a).f = 0 := by
    change eval₂ _ _ (X ^ r - C (a : R)) = _
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,h]; exact sub_self _
  exact ⟨AdjoinRoot.liftAlgHom (pair r a).f f x e,
    AlgHom.ext fun b => AdjoinRoot.liftAlgHom_of (pair r a).f f x e b,
    AdjoinRoot.liftAlgHom_root (pair r a).f f x e⟩

theorem step_ext {f g : Step r a →ₐ[ℂ] S}
    (e : f.comp (stepMap r a) = g.comp (stepMap r a))
    (k : f (stepRoot r a) = g (stepRoot r a)) : f = g :=
  AdjoinRoot.algHom_ext' e k

end AdjoiningRoots

end LeanK6.Divisibility.RootAlgebra
end
