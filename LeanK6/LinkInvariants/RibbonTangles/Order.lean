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

public import LeanK6.LinkInvariants.RibbonTangles.Pack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Passing cables over each other and opening tensor products (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


namespace Pack

variable {I : Type*} {m : I → ℕ} {L : Integral K J}
    (A : ∀ i, Cable ρ T hs L (m i)) {s t : List I}
    {E : Type} {c : E → I} {u v w z : List E}


attribute [local implicit_reducible] bundle
open Signed

/-- A port permutation acts by a braid on whole bundles. Naturality
against invariant columns and rows removes all the crossings there. -/
theorem permute (c : E → I) (p : u.Perm v) :
    ∃ f, Arrow (ends A c u) (ends A c v) f ∧
      (∀ x, f * up A c u x = up A c v x) ∧
      (∀ x, down A c v x * f = down A c u x) := by
  induction p with
  | nil => exact ⟨1,Arrow.ident _,fun _ => Matrix.one_mul _,fun _ => Matrix.mul_one _⟩
  | cons e p ih =>
      obtain ⟨f,hf,hu,hv⟩ := ih
      refine ⟨_,(Arrow.ident (A (c e)).X).pair hf,fun x => ?_,fun x => ?_⟩
      · rw [up_cons,up_cons,tall_mul,Matrix.one_mul,hu]
      · rw [down_cons,down_cons,wide_mul,Matrix.mul_one,hv]
  | swap a b l =>
      let X := (A (c b)).X
      let Y := (A (c a)).X
      let Z := ends A c l
      refine ⟨_,((Arrow.assocInv X Y Z).trans
        ((Arrow.cross X Y).pair (Arrow.ident Z))).trans (Arrow.assoc Y X Z),?_,?_⟩
      · intro x
        simp only [up_cons]
        rw [Matrix.mul_assoc,Matrix.mul_assoc,tall_assoc',tall_mul,Matrix.one_mul]
        rw [tall_cross _ _ T ((A (c b)).vertex (x b)) ((A (c a)).vertex (x a)),tall_assoc]
      · intro x
        simp only [down_cons]
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,wide_assoc,wide_mul,Matrix.mul_one]
        rw [wide_cross _ _ T ((A (c b)).covector (x b)) ((A (c a)).covector (x a)),wide_assoc']
  | trans p q ih jh =>
      obtain ⟨f,hf,hu,hv⟩ := ih
      obtain ⟨g,hg,hu',hv'⟩ := jh
      refine ⟨_,hf.trans hg,fun x => ?_,fun x => ?_⟩
      · rw [Matrix.mul_assoc,hu,hu']
      · rw [← Matrix.mul_assoc,hv',hv]

theorem reorder {F : Chart K m c} (hF : Shows (drawn A) c u v F)
    (p : u.Perm w) (q : v.Perm z) : Shows (drawn A) c w z F := by
  obtain ⟨f,hf,h⟩ := (show_iff A).mp hF
  obtain ⟨g,hg,hu,_⟩ := permute A c p.symm
  obtain ⟨k,hk,_,hv⟩ := permute A c q
  refine (show_iff A).mpr ⟨_,(hg.trans hf).trans hk,fun x y => ?_⟩
  rw [h,← Matrix.mul_assoc (down A c z y) k,hv,Matrix.mul_assoc _ (f * g),
    Matrix.mul_assoc f,hu,← Matrix.mul_assoc]

theorem separate (c : E → I) (u w : List E) :
    ∃ f, Arrow (ends A c (u ++ w)) ((ends A c u).tensor (ends A c w)) f ∧
      ∀ x, f * up A c (u ++ w) x = tall (up A c u x) (up A c w x) := by
  induction u with
  | nil => exact ⟨_,Arrow.leftInv _,fun x => tall_left' _⟩
  | cons i u ih =>
      obtain ⟨f,hf,h⟩ := ih
      refine ⟨_,((Arrow.ident (A (c i)).X).pair hf).trans
        (Arrow.assocInv _ _ _), fun x => ?_⟩
      erw [up_cons A (u := u ++ w) i x]
      rw [up_cons,Matrix.mul_assoc,tall_mul,
        Matrix.one_mul,h,tall_assoc']

theorem combine (c : E → I) (u w : List E) :
    ∃ f, Arrow ((ends A c u).tensor (ends A c w)) (ends A c (u ++ w)) f ∧
      ∀ x, down A c (u ++ w) x * f = wide (down A c u x) (down A c w x) := by
  induction u with
  | nil => exact ⟨_,Arrow.left _,fun x => wide_left _⟩
  | cons i u ih =>
      obtain ⟨f,hf,h⟩ := ih
      refine ⟨_,(Arrow.assoc _ _ _).trans ((Arrow.ident (A (c i)).X).pair hf),fun x => ?_⟩
      erw [down_cons A (u := u ++ w) i x]
      rw [down_cons,← Matrix.mul_assoc,wide_mul,
        Matrix.mul_one,h,wide_assoc]

end Pack
end LeanK6.Ribbon
