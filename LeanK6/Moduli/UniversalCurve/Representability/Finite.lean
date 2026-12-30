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

public import LeanK6.Moduli.UniversalCurve.Representability.Coordinates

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

variable {d : Data m S.unop} (p : AffineFiber (S:=S) d) (A : Distance m)

def parameter {R : Type} [CommRing R] (north : Bool) (x : R) : PLine R :=
  if north then reciprocal x else PLine.affine x

theorem parameter_injective {R : Type} [CommRing R] (b : Bool) :
    Function.Injective (parameter (R:=R) b) := by
  cases b
  · exact PLine.affine_injective
  · exact reciprocal_injective

theorem parameter_map {R B : Type} [CommRing R] [CommRing B] (b : Bool) (g : R →+* B) (x : R) :
    PLine.map g (parameter b x) = parameter b (g x) := by
  cases b
  · exact PLine.map_affine g x
  · exact reciprocal_map g x

def side {R : Type} [CommRing R] (b : Bool) (v : Homogeneous R) : R :=
  if b then v.num else v.den

theorem parameter_iff {R : Type} [CommRing R] (b : Bool) (v : Homogeneous R) :
    (∃ c : R, PLine.mk v = parameter b c) ↔ IsUnit (side b v) := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨u,n,d⟩ := (show v.Agree (if b then ⟨1,c,isCoprime_one_left⟩ else
      Homogeneous.affine c) from by cases b <;> exact PLine.eq.mp h).symm.scale
    cases b
    · rw [show side false v = v.den from rfl,d]
      simpa only [Homogeneous.affine,ite_false,Bool.false_eq_true,mul_one] using u.isUnit
    · rw [show side true v = v.num from rfl,n]
      simpa only [ite_true,mul_one] using u.isUnit
  · intro h
    cases b
    · change IsUnit v.den at h
      exact ⟨v.num * (↑h.unit⁻¹ : R),
        PLine.eq.mpr ((v.agree_affine _).mpr (by rw [mul_assoc,h.val_inv_mul,mul_one]))⟩
    · change IsUnit v.num at h
      refine ⟨v.den * (↑h.unit⁻¹ : R),PLine.eq.mpr ?_⟩
      change v.num * (v.den * (↑h.unit⁻¹ : R)) = 1 * v.den
      rw [mul_left_comm,h.mul_val_inv,mul_one,one_mul]

theorem glue_parameter (b : Bool)
    (e : ∀ {T : Site} (f : T ⟶ S) (hf : available p f),
      ∃ x : T.unop, eval A.ne (present p f hf) = parameter b x) :
    ∃ x : S.unop, Has p A (parameter b x) := by
  let x : ∀ {T : Site} (f : T ⟶ S), available p f → T.unop :=
    fun f hf => (e f hf).choose
  have hx {T : Site} (f : T ⟶ S) (hf : available p f) :
      eval A.ne (present p f hf) = parameter b (x f hf) := (e f hf).choose_spec
  have natural {T U : Site} (f : T ⟶ S) (hf : available p f) (g : U ⟶ T) :
      g.unop.hom (x f hf) = @x U (g ≫ f) ((available p).downward_closed hf g) := by
    apply parameter_injective b
    change parameter b (g.unop.hom.toRingHom (x f hf)) = _
    rw [← parameter_map,← hx,← eval_map,present_change,hx]
  obtain ⟨z,hz⟩ := Frame.Transport.glue_scalar (available_cover p) x natural
  refine ⟨z,?_⟩
  intro T f u r
  have hf : available p f := ⟨u,r⟩
  have eq := (embed (S:=T) _).injective (r.symm.trans (display p f hf))
  rw [eq,hx,parameter_map]
  exact congrArg (parameter b) (hz _ _).symm

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
