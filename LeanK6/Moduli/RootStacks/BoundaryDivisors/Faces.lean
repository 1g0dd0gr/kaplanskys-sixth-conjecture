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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Reduced

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

namespace Principal
variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

abbrev Rest (s : Set I) := {i // i ∉ s}

def extend (s : Set I) {A : Type} [Zero A] (z : Rest s → A) (i : I) : A :=
  if h : i ∉ s then z ⟨i,h⟩ else 0

omit [Fintype I] in
theorem extend_free {s : Set I} {A : Type} [Zero A] (z : Rest s → A) (i : Rest s) :
    extend s z i.val = z i := dite_eq_left i.property

omit [Fintype I] in
theorem extend_zero {s : Set I} {A : Type} [Zero A] (z : Rest s → A) {i : I} (h : i ∈ s) :
    extend s z i = 0 := dite_eq_right (not_not_intro h)

def restrictPoly (s : Set I) : MvPolynomial (Rest s) ℂ := aeval (extend s X) p

abbrev face (s : Set I) := space (restrictPoly p s)

variable (s : Set I)

omit [Fintype I] in
theorem face_eval (z : Rest s → R) :
    aeval z (restrictPoly p s) = aeval (extend s z) p := by
  rw [restrictPoly,comp_aeval_apply]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  by_cases h : i ∈ s
  · rw [extend_zero _ h,map_zero,extend_zero _ h]
  · exact (congrArg (aeval z) (extend_free X ⟨i,h⟩)).trans ((aeval_X _ _).trans
      (extend_free z ⟨i,h⟩).symm)

def embed (x : (face p s).Pt R) : (space p).Pt R :=
  ofUnit p (extend s (read _ x)) (by rw [← face_eval]; exact unit _ _)

theorem embed_zero (x : (face p s).Pt R) {i : I} (h : i ∈ s) :
    read p (embed p s x) i = 0 := extend_zero _ h

theorem embed_free (x : (face p s).Pt R) (i : Rest s) :
    read p (embed p s x) i.val = read (restrictPoly p s) x i := extend_free _ i

theorem embed_injective : Function.Injective (embed p s (R:=R)) := by
  intro x y eq
  apply read_injective
  funext i
  rw [← embed_free,← embed_free,eq]

theorem extend_read (x : (space p).Pt R) (hx : ∀ i ∈ s, read p x i = 0) :
    extend s (fun i => read p x i.val) = read p x := by
  funext i
  by_cases h : i ∈ s
  · rw [extend_zero _ h,hx i h]
  · exact extend_free _ ⟨i,h⟩

def coordinates (x : (space p).Pt R) (hx : ∀ i ∈ s, read p x i = 0) : (face p s).Pt R :=
  ofUnit (restrictPoly p s) (fun i => read p x i.val)
    (by rw [face_eval,extend_read p s x hx]; exact unit _ x)

theorem embed_coordinates (x : (space p).Pt R) (hx : ∀ i ∈ s, read p x i = 0) :
    embed p s (coordinates p s x hx) = x :=
  read_injective p (extend_read p s x hx)

def onFace (R : Type) [CommRing R] [Algebra ℂ R] :
    (face p s).Pt R ≃ {x : (space p).Pt R // ∀ i ∈ s, read p x i = 0} where
  toFun x := ⟨embed p s x, fun _ h => embed_zero _ _ x h⟩
  invFun x := coordinates p s x.val x.property
  left_inv _ := embed_injective _ _ (embed_coordinates _ _ _ _)
  right_inv _ := Subtype.ext (embed_coordinates _ _ _ _)

theorem embed_natural (f : R →ₐ[ℂ] S) (x : (face p s).Pt R) :
    embed p s (Affine.push f x) = Affine.push f (embed p s x) := by
  apply read_injective
  funext i
  rw [read_natural,Function.comp_apply]
  by_cases h : i ∈ s
  · rw [embed_zero _ _ _ h,embed_zero _ _ _ h,map_zero]
  · exact (embed_free _ _ _ ⟨i,h⟩).trans (congrArg f (embed_free _ _ x ⟨i,h⟩).symm)

theorem face_smooth (n : ℕ) (h : Fintype.card (Rest s) = n) :
    Smooth (face p s) n :=
  smooth _ _ h

end Principal

end LeanK6.Divisibility.RootAlgebra
end
