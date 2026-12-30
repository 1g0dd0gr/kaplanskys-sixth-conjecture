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

public import LeanK6.ColoredSpheres.Cabling.Boundary

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 180000

/-! Lemma 4.1 on a product of two spheres. The canonical form of a class
restricts on every slice to the canonical form of the restricted class,
and a class is determined by the two restrictions of its form. A tangent
direction at a point is a combination of the paths which start there; the
form is integrated along them. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open Canonical Cochain

section Slice
variable {S E : Type} [AddCommGroup E] [Module ℂ E]

/-- Integrals along the paths which start at a point. -/
def alongPaths : (S → S → E) →ₗ[ℂ] ∀ _ : S, (S →₀ ℂ) →ₗ[ℂ] E where
  toFun f x := Finsupp.linearCombination ℂ fun y => f y x
  map_add' f g := by
    funext x
    apply Finsupp.lhom_ext
    intro y c
    change Finsupp.linearCombination ℂ (fun y => f y x + g y x) (Finsupp.single y c) =
      Finsupp.linearCombination ℂ (fun y => f y x) (Finsupp.single y c) +
        Finsupp.linearCombination ℂ (fun y => g y x) (Finsupp.single y c)
    rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,smul_add]
  map_smul' a f := by
    funext x
    apply Finsupp.lhom_ext
    intro y c
    change Finsupp.linearCombination ℂ (fun y => a • f y x) (Finsupp.single y c) =
      a • Finsupp.linearCombination ℂ (fun y => f y x) (Finsupp.single y c)
    rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,smul_comm]

theorem alongPaths_single (f : S → S → E) (x y : S) :
    alongPaths f x (Finsupp.single y 1) = f y x := by
  change Finsupp.linearCombination ℂ (fun y => f y x) (Finsupp.single y 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

end Slice

variable (h : Theory) {A B : Cover} (a : h.Str A) (b : h.Str B)
  {E : Type} [AddCommGroup E] [Module ℂ E]

/-- The two restrictions of the canonical form to the slices through a point. -/
def twoSlices (ρ : A.group × B.group →* Module.End ℂ E) :
    H1 ρ →ₗ[ℂ] ∀ (_ : A.space) (_ : B.space), ((A.space →₀ ℂ) × (B.space →₀ ℂ)) →ₗ[ℂ] E where
  toFun c x y :=
    (alongPaths (fun p q => h.form (h.prod a b) ρ c (p,y) (q,y)) x).coprod
      (alongPaths (fun p q => h.form (h.prod a b) ρ c (x,p) (x,q)) y)
  map_add' c c' := by
    funext x y
    have e₁ : (fun p q => h.form (h.prod a b) ρ (c+c') (p,y) (q,y)) =
        (fun p q => h.form (h.prod a b) ρ c (p,y) (q,y)) +
          fun p q => h.form (h.prod a b) ρ c' (p,y) (q,y) := by
      funext p q
      rw [map_add]
      rfl
    have e₂ : (fun p q => h.form (h.prod a b) ρ (c+c') (x,p) (x,q)) =
        (fun p q => h.form (h.prod a b) ρ c (x,p) (x,q)) +
          fun p q => h.form (h.prod a b) ρ c' (x,p) (x,q) := by
      funext p q
      rw [map_add]
      rfl
    rw [e₁,e₂,map_add,map_add]
    apply LinearMap.ext
    rintro ⟨v,w⟩
    exact add_add_add_comm _ _ _ _
  map_smul' t c := by
    funext x y
    have e₁ : (fun p q => h.form (h.prod a b) ρ (t • c) (p,y) (q,y)) =
        t • fun p q => h.form (h.prod a b) ρ c (p,y) (q,y) := by
      funext p q
      rw [map_smul]
      rfl
    have e₂ : (fun p q => h.form (h.prod a b) ρ (t • c) (x,p) (x,q)) =
        t • fun p q => h.form (h.prod a b) ρ c (x,p) (x,q) := by
      funext p q
      rw [map_smul]
      rfl
    rw [e₁,e₂,map_smul,map_smul]
    apply LinearMap.ext
    rintro ⟨v,w⟩
    exact (smul_add _ _ _).symm

variable [FiniteDimensional ℂ E]

/-- A class whose form vanishes along both slices through every point is zero. -/
theorem twoSlices_injective [Nonempty A.space] [Nonempty B.space]
    (ρ : A.group × B.group →* Module.End ℂ E) (hρ : Semisimple ρ) :
    Function.Injective (twoSlices h a b ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have first (p q : A.space) (y : B.space) : h.form (h.prod a b) ρ c (p,y) (q,y) = 0 := by
    have k := LinearMap.congr_fun (congrFun (congrFun hc q) y) (Finsupp.single p 1,0)
    change alongPaths (fun p q => h.form (h.prod a b) ρ c (p,y) (q,y)) q (Finsupp.single p 1) +
      alongPaths (fun p' q' => h.form (h.prod a b) ρ c (q,p') (q,q')) y 0 = 0 at k
    rwa [map_zero,add_zero,alongPaths_single] at k
  have second (x : A.space) (p q : B.space) : h.form (h.prod a b) ρ c (x,p) (x,q) = 0 := by
    have k := LinearMap.congr_fun (congrFun (congrFun hc x) q) (0,Finsupp.single p 1)
    change alongPaths (fun p' q' => h.form (h.prod a b) ρ c (p',q) (q',q)) x 0 +
      alongPaths (fun p q => h.form (h.prod a b) ρ c (x,p) (x,q)) q (Finsupp.single p 1) = 0 at k
    rwa [map_zero,zero_add,alongPaths_single] at k
  have : Nonempty (A.prod B).space := by
    obtain ⟨x⟩ := ‹Nonempty A.space›
    obtain ⟨y⟩ := ‹Nonempty B.space›
    exact ⟨(x,y)⟩
  apply h.form_injective (h.prod a b) ρ hρ c
  rintro ⟨x,y⟩ ⟨x',y'⟩
  have k := h.form_sub (h.prod a b) ρ hρ c (x,y) (x',y) (x',y')
  rw [second,sub_zero,first] at k
  exact k

/-- The canonical forms on the slices parallel to one factor. The local
system on the slice does not depend on the point of the other factor. -/
def sliceFamily {S T G : Type} [Group G] (base : T) (p : Period ℂ G E)
    (L : H1 p.T →ₗ[ℂ] S → S → E) : Canonical.Family (fun _ : S => S →₀ ℂ) T p where
  base := base
  p _ := p
  origin := rfl
  transport _ := LinearEquiv.refl ℂ E
  equiv _ _ _ := rfl
  offset _ := 0
  prism _ g := by
    rw [map_zero,sub_zero,add_zero]
    rfl
  parallel _ _ := LinearEquiv.refl ℂ E
  form _ := alongPaths.comp L
  natural _ c x v := by
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl

/-- Lemma 4.1 for the product test. -/
def productForm (x₀ : A.space) (y₀ : B.space) (q : Period ℂ (A.group × B.group) E)
    (hq : Semisimple q.T) : ProductForm q where
  X := A.space
  Y := B.space
  TX _ := A.space →₀ ℂ
  TY _ := B.space →₀ ℂ
  left := sliceFamily y₀ (q.pull (MonoidHom.inl _ _)) (h.form a (q.T.comp (MonoidHom.inl _ _)))
  right := sliceFamily x₀ (q.pull (MonoidHom.inr _ _)) (h.form b (q.T.comp (MonoidHom.inr _ _)))
  form := twoSlices h a b q.T
  faithful := by
    have : Nonempty A.space := ⟨x₀⟩
    have : Nonempty B.space := ⟨y₀⟩
    exact twoSlices_injective h a b q.T hq
  pull₁ x y u := by
    change alongPaths (fun p p' => h.form (h.prod a b) q.T (cls q) (p,y) (p',y)) x u +
      alongPaths (fun p p' => h.form (h.prod a b) q.T (cls q) (x,p) (x,p')) y 0 =
      alongPaths (h.form a (q.T.comp (MonoidHom.inl _ _)) (cls (q.pull (MonoidHom.inl _ _)))) x u
    rw [map_zero,add_zero]
    exact LinearMap.congr_fun (congrFun (congrArg alongPaths (funext fun p => funext fun p' =>
      (h.pull (h.alg_left a b y) q.T hq (cls q) p p').symm)) x) u
  pull₂ x y v := by
    change alongPaths (fun p p' => h.form (h.prod a b) q.T (cls q) (p,y) (p',y)) x 0 +
      alongPaths (fun p p' => h.form (h.prod a b) q.T (cls q) (x,p) (x,p')) y v =
      alongPaths (h.form b (q.T.comp (MonoidHom.inr _ _)) (cls (q.pull (MonoidHom.inr _ _)))) y v
    rw [map_zero,zero_add]
    exact LinearMap.congr_fun (congrFun (congrArg alongPaths (funext fun p => funext fun p' =>
      (h.pull (h.alg_right a b x) q.T hq (cls q) p p').symm)) y) v

end LeanK6.PeriodMaps.Harmonic
end
