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

public import LeanK6.Moduli.RootStacks.Equations.ChartRing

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

structure BasicOpen (t : R) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℂ A]
  ι : R →ₐ[ℂ] A
  unit : IsUnit (ι t)
  etale : ι.toRingHom.Etale
  fractions : ∀ x : A, ∃ (n : ℕ) (b : R), x * ι t ^ n = ι b
  lift : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S), IsUnit (f t) →
    ∃ g : A →ₐ[ℂ] S, g.comp ι = f
  unique : ∀ {S : Type} [CommRing S] [Algebra ℂ S] {f g : A →ₐ[ℂ] S},
    f.comp ι = g.comp ι → f = g

attribute [instance] BasicOpen.ring BasicOpen.alg

def away (t : R) : BasicOpen t where
  A := Localization.Away t
  ι := IsScalarTower.toAlgHom ℂ R _
  unit := IsLocalization.Away.algebraMap_isUnit t
  etale := RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway t)
  fractions := IsLocalization.Away.surj t
  lift _ h := ⟨IsLocalization.Away.liftAlgHom t h,
    AlgHom.ext (fun b => IsLocalization.Away.lift_eq t h b)⟩
  unique h := AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers t)
    (congrArg AlgHom.toRingHom h))

namespace Slice

variable {U : Tree m}

def openDenom (T U : Tree m) (r : ℕ) : Ring T r :=
  (overlap T U).val (universal T r).base

theorem openDenom_eval (U : Tree m) (x : Slice T r R) :
    x.eval (openDenom T U r) = (overlap T U).val x.base := by
  change x.eval.toRingHom _ = _
  rw [openDenom,Test.map,← base_push,universal_eval]

theorem open_iff (U : Tree m) (x : Slice T r R) :
    IsUnit (x.eval (openDenom T U r)) ↔ x.base.Meets U := by
  rw [openDenom_eval]

abbrev Restriction (T U : Tree m) (r : ℕ) := BasicOpen (openDenom T U r)

namespace Restriction

variable (B : Restriction T U r)

def point : Slice T r B.A := (universal T r).push B.ι.toRingHom

theorem coord : (point B).eval = B.ι := by rw [point,eval_push,eval_universal]; rfl

theorem meets : (point B).base.Meets U :=
  (open_iff _ _).mp (by rw [coord]; exact B.unit)

theorem etale : (point B).eval.toRingHom.Etale := by rw [coord]; exact BasicOpen.etale B

theorem represent {x : Slice T r R} (o : x.base.Meets U) :
    ∃ f : B.A →ₐ[ℂ] R, (point B).push f.toRingHom = x := by
  obtain ⟨f,ef⟩ := B.lift x.eval ((open_iff _ _).mpr o)
  exact ⟨f,eval_injective (by rw [eval_push,coord,ef])⟩

theorem unique {f g : B.A →ₐ[ℂ] R} (e : (point B).push f.toRingHom = (point B).push g.toRingHom) :
    f = g := by
  have h := congrArg eval e
  rw [eval_push,eval_push,coord] at h
  exact BasicOpen.unique B h

end Restriction

end Slice

end LeanK6.Divisibility.RootAlgebra
end
