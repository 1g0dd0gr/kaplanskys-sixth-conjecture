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

public import LeanK6.Moduli.UniversalCurve.Representability.Finite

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

open Components

theorem detected_unit {A : Type} [CommRing A] [Algebra ℂ A] (x : A)
    (e : ∀ (K : Type) [Field K] [Algebra ℂ K] (h : A →ₐ[ℂ] K), IsUnit (h x)) :
    IsUnit x := by
  by_contra ne
  obtain ⟨M,hM,l⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp ne)
  let := Ideal.Quotient.field M
  have h := (e (A ⧸ M) (Ideal.Quotient.mkₐ ℂ M)).ne_zero
  exact h (Ideal.Quotient.eq_zero_iff_mem.mpr (l (Ideal.subset_span (Set.mem_singleton x))))

theorem side_map {A B : Type} [CommRing A] [CommRing B] (b : Bool) (f : A →+* B)
    (v : Homogeneous A) : f (side b v) = side b (v.push f) := by cases b <;> rfl

variable {d : Data m S.unop} (p : AffineFiber (S:=S) d) (A : Distance m)

theorem unit_test (b : Bool)
    (e : ∀ (K : Type) [Field K] [Algebra ℂ K] (f : spec K ⟶ S),
      ∃ x : K, Has (transport f p) A (parameter b x)) :
    ∃ x : S.unop, Has p A (parameter b x) := by
  apply glue_parameter p A b
  intro T f hf
  obtain ⟨v,t⟩ := Quotient.exists_rep (Components.eval A.ne (present p f hf))
  rw [← t]
  apply (parameter_iff b v).mpr
  apply detected_unit
  intro K _ _ g
  let u : spec K ⟶ T := (CommAlgCat.ofHom g).op
  obtain ⟨x,hx⟩ := e K (u ≫ f)
  change IsUnit (g.toRingHom (side b v))
  rw [side_map,← parameter_iff]
  refine ⟨x,?_⟩
  have l : transport (u ≫ f) p = embed (S:=spec K) (imageOf d (u ≫ f))
      (Data.Moving.baseChange _ g.toRingHom (present p f hf)) :=
    (transport_comp f u p).symm.trans ((congrArg (transport u) (display p f hf)).trans
      (transport_embed u _))
  rw [l] at hx
  have r := (has_embed _ _ _).mp hx
  rw [eval_map,← t] at r
  exact r

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
