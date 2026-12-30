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

public import LeanK6.Moduli.UniversalCurve.Representability.Nodal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

open TrivSqZeroExt Data.Moving

abbrev dual (S : Site) := spec (DualNumber S.unop)

def zeroSection (S : Site) : S ⟶ dual S :=
  (CommAlgCat.ofHom (fstHom ℂ S.unop S.unop)).op

def scalarSection (S : Site) : dual S ⟶ S :=
  (CommAlgCat.ofHom (inlAlgHom ℂ S.unop S.unop)).op

theorem split (S : Site) : zeroSection S ≫ scalarSection S = 𝟙 S := rfl

theorem through_zero {K : Type} [Field K] [Algebra ℂ K] (f : spec K ⟶ dual S) :
    f = (f ≫ scalarSection S) ≫ zeroSection S := by
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  let g : DualNumber S.unop →ₐ[ℂ] K := f.unop.hom
  change g x = g (inl x.fst)
  have h : g (inr x.snd) = 0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    rw [← map_pow,pow_two,inr_mul_inr,map_zero]
  exact (congrArg g (inl_fst_add_inr_snd_eq x).symm).trans
    ((map_add _ _ _).trans (by rw [h,add_zero]))

variable {d : Data m S.unop} (u : AffineFiber (S:=dual S) (overDual d)) (A : Distance m)

def center : AffineFiber (S:=S) d := transport (zeroSection S) u

theorem center_embed (q : Data.Curve (overDual d)) :
    center (S:=S) (embed (S:=dual S) _ q) = embed (S:=S) d (Data.Moving.center d q) :=
  transport_embed _ _

theorem lift_parameter (b : Bool) (x : S.unop) (e : Has (center (S:=S) u) A (parameter b x)) :
    ∃ v : S.unop, Has u A (parameter b (inl x + inr v : DualNumber S.unop)) := by
  have h : ∃ w : DualNumber S.unop, Has u A (parameter b w) := by
    apply unit_test u A b
    intro K _ _ f
    let g := f ≫ scalarSection S
    have l : Has (transport g (center u)) A
        (PLine.map g.unop.hom.toRingHom (parameter b x)) := e.restrict g
    rw [parameter_map,center,transport_comp] at l
    exact ⟨g.unop.hom x,(by
      rw [through_zero f]
      exact l)⟩
  obtain ⟨w,h⟩ := h
  have r : Has (center (S:=S) u) A
      (PLine.map (zeroSection S).unop.hom.toRingHom (parameter b w)) :=
    h.restrict (zeroSection S)
  rw [parameter_map] at r
  have t : w.fst = x := parameter_injective b (r.unique e)
  refine ⟨w.snd,?_⟩
  rw [← t,inl_fst_add_inr_snd_eq]
  exact h

theorem lift_finite (x : S.unop) (e : FiniteAt (center (S:=S) u) A x) :
    ∃ v : S.unop, FiniteAt u A (inl x + inr v : DualNumber S.unop) :=
  lift_parameter u A false x e

theorem lift_reciprocal (x : S.unop) (e : NorthAt (center (S:=S) u) A x) :
    ∃ v : S.unop, NorthAt u A (inl x + inr v : DualNumber S.unop) :=
  lift_parameter u A true x e

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
