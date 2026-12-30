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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineRigidChart
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.ProjectiveLine.Fixing

open Universal

variable {K : Type} [Field K] [Algebra ℂ K]

def evaluateAt (x : K) : spec K ⟶ affine (spec K) :=
  let := ((algebraMap K (Polynomial K)).comp (algebraMap ℂ K)).toAlgebra
  (CommAlgCat.ofHom (show Polynomial K →ₐ[ℂ] K from
    { __ := Polynomial.evalRingHom x
      commutes' _ := Polynomial.eval_C })).op

theorem evaluateAt_base (x : K) :
    evaluateAt x ≫ origin (spec K) = 𝟙 (spec K) := by
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun _ => Polynomial.eval_C

theorem evaluateAt_value (p : Polynomial K) (x : K) :
    send (evaluateAt x) ≫ valueAt (origin (spec K)) (PLine.affine p) =
      Geometry.constant (PLine.affine (p.eval x)) := by
  rw [pull_affine,evaluateAt_base]
  rfl

theorem constant_injective {x y : K}
    (h : Geometry.constant (PLine.affine x) = Geometry.constant (PLine.affine y)) : x = y :=
  affine_injective (𝟙 (spec K)) h

theorem identity {K : Type} [Field K] [Infinite K] (p q : Polynomial K)
    (h : ∀ x : K, q.eval (p.eval x) = x)
    (z : p.eval 0 = 0) (u : p.eval 1 = 1) : p = Polynomial.X := by
  have k : q.comp p = Polynomial.X := Polynomial.funext fun x => by
    rw [Polynomial.eval_comp,h,Polynomial.eval_X]
  have l := congrArg Polynomial.natDegree k
  rw [Polynomial.natDegree_comp,Polynomial.natDegree_X] at l
  obtain ⟨a,b,rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (Nat.eq_one_of_dvd_one (dvd_of_mul_left_eq q.natDegree l)).le
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    mul_zero,zero_add] at z
  subst b
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    mul_one,add_zero] at u
  rw [u,Polynomial.C_1,one_mul,Polynomial.C_0,add_zero]

variable (e : line (spec K) ≅ line (spec K))
variable (hb : e.hom ≫ proj (spec K) = proj (spec K))
variable (hi : Geometry.constant (PLine.infinity (R:=K)) ≫ e.hom =
  Geometry.constant (PLine.infinity (R:=K)))

include hb hi

theorem polynomial_action :
    ∃ p : Polynomial K, ∀ x : K, Geometry.constant (PLine.affine x) ≫ e.hom =
      Geometry.constant (PLine.affine (p.eval x)) := by
  obtain ⟨p,h⟩ := affine_image e hb hi (origin (spec K)) (Polynomial.X : Polynomial K)
  refine ⟨p,?_⟩
  intro x
  have g := congrArg (fun v : space (affine (spec K)) ⟶ line (spec K) => send (evaluateAt x) ≫ v) h
  dsimp only at g
  rw [← Category.assoc,evaluateAt_value,evaluateAt_value,Polynomial.eval_X] at g
  exact g

theorem fixes_finite [Infinite K]
    (h0 : Geometry.constant (PLine.affine (0:K)) ≫ e.hom = Geometry.constant (PLine.affine (0:K)))
    (h1 : Geometry.constant (PLine.affine (1:K)) ≫ e.hom = Geometry.constant (PLine.affine (1:K)))
    (x : K) : Geometry.constant (PLine.affine x) ≫ e.hom = Geometry.constant (PLine.affine x) := by
  obtain ⟨p,l⟩ := polynomial_action e hb hi
  have b : e.inv ≫ proj (spec K) = proj (spec K) := by
    rw [← cancel_epi e.hom,e.hom_inv_id_assoc,hb]
  have i : Geometry.constant (PLine.infinity (R:=K)) ≫ e.inv =
      Geometry.constant (PLine.infinity (R:=K)) := by
    rw [← cancel_mono e.hom,Category.assoc,e.inv_hom_id,Category.comp_id,hi]
  obtain ⟨q,r⟩ := polynomial_action e.symm b i
  have k (z : K) : q.eval (p.eval z) = z := by
    apply constant_injective
    rw [← r,← l,Iso.symm_hom,Category.assoc,e.hom_inv_id,Category.comp_id]
  have eq := identity p q k (constant_injective ((l 0).symm.trans h0))
    (constant_injective ((l 1).symm.trans h1))
  rw [l,eq,Polynomial.eval_X]

end Models.ProjectiveLine.Fixing

end LeanK6.Divisibility.RootAlgebra.Ratios
end
