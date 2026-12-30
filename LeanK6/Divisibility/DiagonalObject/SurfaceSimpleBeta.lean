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

public import LeanK6.Divisibility.DiagonalObject.SurfaceBlockScalars

@[expose] public section
noncomputable section
set_option maxRecDepth 5200
namespace LeanK6.TraceBounds.Plank.SurfaceSummands
open Module Matrix HopfAlgebra
open LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Diagonal
open scoped Matrix TensorProduct DirectSum

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
variable {n : ℕ} {d : Fin n → ℕ}
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

abbrev projTerm (K : Type) [Field K] (d : Fin n → ℕ) (k : Fin n) :=
  DirectSum.component K (Fin n) (term K d) k

abbrev inclTerm (K : Type) [Field K] (d : Fin n → ℕ) (k : Fin n) :=
  DirectSum.lof K (Fin n) (term K d) k

abbrev litBeta (K : Type) [Field K] (d : Fin n → ℕ) :=
  DirectSum.toModule K (Fin n) K (fun i => contractRight K (J K d i))

theorem beta_on_incl (i : Fin n) :
    (litBeta K d).comp (inclTerm K d i) = contractRight K (J K d i) := by
  apply LinearMap.ext
  intro v
  exact DirectSum.toModule_lof (φ := fun k => contractRight K (J K d k)) K i v

theorem onSum_incl (k : Fin n) (a c : H) : (onSum b hb a c).comp (inclTerm K d k) =
    (inclTerm K d k).comp (pairAction b hb k k a c) := by
  apply LinearMap.ext
  intro v
  exact DirectSum.toModule_lof K k v

theorem proj_onSum (k : Fin n) (a c : H) : (projTerm K d k).comp (onSum b hb a c) =
    (pairAction b hb k k a c).comp (projTerm K d k) := by
  apply DirectSum.linearMap_ext
  intro l
  apply LinearMap.ext
  intro v
  change projTerm K d k (onSum b hb a c (inclTerm K d l v)) =
    pairAction b hb k k a c (projTerm K d k (inclTerm K d l v))
  rw [show onSum b hb a c (inclTerm K d l v) = _ from LinearMap.congr_fun (onSum_incl b hb l a c) v]
  change projTerm K d k (inclTerm K d l _) = _
  by_cases h : l = k
  · subst l
    simp [projTerm,inclTerm]
  · simp [projTerm,inclTerm,DirectSum.component.of,h]

variable {i j : Fin n}

def SimpleLift (g : pairTerm K d i j →ₗ[K] diagSum K d) : Prop :=
  ∀ a c, g.comp (pairAction b hb i j a c) = (onSum b hb a c).comp g

theorem lift_component {g : pairTerm K d i j →ₗ[K] diagSum K d} (hg : SimpleLift b hb g)
    (k : Fin n) : blockHom b hb ((projTerm K d k).comp g) := by
  intro a c
  rw [LinearMap.comp_assoc,hg,← LinearMap.comp_assoc,proj_onSum,LinearMap.comp_assoc]

theorem scalar_incl_lift (i : Fin n) (c : K) : SimpleLift b hb (c • inclTerm K d i) := by
  intro a h
  rw [LinearMap.smul_comp, LinearMap.comp_smul,onSum_incl]

include hs
variable [hd : ∀ i, NeZero (d i)]

theorem lift_off {g : pairTerm K d i j →ₗ[K] diagSum K d} (hg : SimpleLift b hb g)
    (hij : i ≠ j) : g = 0 := by
  apply LinearMap.ext
  intro v
  apply DirectSum.ext_component K
  intro k
  have he := block_off b hb hs (lift_component b hb hg k)
    (show i ≠ k ∨ j ≠ k from by by_cases h : i = k; exact Or.inr (fun q => hij (h.trans q.symm)); exact Or.inl h)
  exact LinearMap.congr_fun he v

theorem lift_diag (i : Fin n) {g : term K d i →ₗ[K] diagSum K d} (hg : SimpleLift b hb g) :
    ∃ c : K, g = c • inclTerm K d i := by
  obtain ⟨c,he⟩ := block_diag b hb hs i (lift_component b hb hg i)
  refine ⟨c, LinearMap.ext fun v => DirectSum.ext_component K fun k => ?_⟩
  by_cases h : k = i
  · subst k
    change projTerm K d i (g v) = projTerm K d i (c • inclTerm K d i v)
    rw [map_smul,DirectSum.component.lof_self]
    exact LinearMap.congr_fun he v
  · have hzero := block_off b hb hs (lift_component b hb hg k) (.inl (Ne.symm h))
    change projTerm K d k (g v) = projTerm K d k (c • inclTerm K d i v)
    rw [map_smul,DirectSum.component.of,dite_eq_right (Ne.symm h),smul_zero]
    exact LinearMap.congr_fun hzero v

/-- The map of §7.2 is bijective on each simple pair. -/
theorem simple_beta_existsUnique (i j : Fin n) (f : Dual K (pairTerm K d i j))
    (hf : Invariant (actL b hb i j) (actR b hb i j) f) :
    ∃! g : pairTerm K d i j →ₗ[K] diagSum K d,
      SimpleLift b hb g ∧ ((LinearMap.applyₗ (R:=K) (1:H)).comp (sumIso b hs).toLinearMap).comp g = f := by
  rw [beta_sum b hb hs]
  by_cases h : i = j
  · subst j
    obtain ⟨c,rfl⟩ := form_diag b hb hs i hf
    refine ⟨c • inclTerm K d i, ⟨scalar_incl_lift b hb i c, ?_⟩, ?_⟩
    · rw [LinearMap.comp_smul,beta_on_incl]
    · rintro g ⟨hg,he⟩
      obtain ⟨x,rfl⟩ := lift_diag b hb hs i hg
      rw [LinearMap.comp_smul,beta_on_incl] at he
      rw [smul_left_injective K (evaluation_nonzero (K:=K) (d:=d) i) he]
  · have hzero := form_off b hb hs h hf
    subst f
    refine ⟨0, ⟨?_, by simp⟩, fun g hg => lift_off b hb hs hg.1 h⟩
    intro a c
    simp

theorem literal_lift_ext (i : Fin n) {g h : term K d i →ₗ[K] diagSum K d}
    (hg : SimpleLift b hb g) (hh : SimpleLift b hb h)
    (e : (litBeta K d).comp g = (litBeta K d).comp h) : g = h := by
  obtain ⟨r,rfl⟩ := lift_diag b hb hs i hg
  obtain ⟨s,rfl⟩ := lift_diag b hb hs i hh
  simp only [LinearMap.comp_smul,beta_on_incl] at e
  rw [smul_left_injective K (evaluation_nonzero (K:=K) (d:=d) i) e]

omit [∀ i, NeZero (d i)] in
theorem native_term_lift (G : Module.End K (Dual K H))
    (hg : Equivariant (leftAction K H) (rightAction K H) G) (i : Fin n) :
    SimpleLift b hb ((sumIso b hs).symm.toLinearMap.comp
      (G.comp ((sumIso b hs).toLinearMap.comp (inclTerm K d i)))) := by
  intro a c
  apply LinearMap.ext
  intro v
  apply (sumIso b hs).injective
  let E := sumIso b hs
  let ι := inclTerm K d i
  let z := E.symm (G (E (ι v)))
  change E (E.symm (G (E (ι (pairAction b hb i i a c v))))) = E (onSum b hb a c z)
  rw [LinearEquiv.apply_symm_apply]
  have li : ι (pairAction b hb i i a c v) = onSum b hb a c (ι v) :=
    (LinearMap.congr_fun (onSum_incl b hb i a c) v).symm
  have η (x : diagSum K d) : E (onSum b hb a c x) =
      leftAction K H a (rightAction K H c (E x)) :=
    (LinearMap.congr_fun (sum_equivariant b hb hs a c) x).symm
  rw [li,η,η,show E z = G (E (ι v)) from E.apply_symm_apply _]
  apply LinearMap.ext
  intro t
  change G (leftAction K H a (rightAction K H c (E (ι v)))) t =
    G (E (ι v)) ((antipode K a * t)*c)
  rw [hg.1,hg.2]

theorem lift_form (i j : Fin n) (g : pairTerm K d i j →ₗ[K] diagSum K d)
    (hg : SimpleLift b hb g) : Invariant (actL b hb i j) (actR b hb i j) ((litBeta K d).comp g) := by
  by_cases h : i = j
  · subst j
    obtain ⟨c,rfl⟩ := lift_diag b hb hs i hg
    rw [LinearMap.comp_smul,beta_on_incl]
    intro a v
    have e := evaluation_invariant b hb hs i a v
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [e]; ring
  · rw [lift_off b hb hs hg h,LinearMap.comp_zero]
    intro a v
    simp

omit hs hd in
def simpleLifts (i j : Fin n) : Submodule K (pairTerm K d i j →ₗ[K] diagSum K d) where
  carrier := {g | SimpleLift b hb g}
  zero_mem' := fun a c => by simp
  add_mem' := fun {x y} hx hy a c => by rw [LinearMap.add_comp,LinearMap.comp_add,hx,hy]
  smul_mem' := fun c x hx a z => by rw [LinearMap.smul_comp,LinearMap.comp_smul,hx]

omit hs hd in
def simpleForms (i j : Fin n) : Submodule K (Dual K (pairTerm K d i j)) where
  carrier := {f | Invariant (actL b hb i j) (actR b hb i j) f}
  zero_mem' := fun a v => by simp
  add_mem' := fun {x y} hx hy a v => by simp [LinearMap.add_apply,hx a v,hy a v,mul_add]
  smul_mem' := fun c x hx a v => by
    simp only [LinearMap.smul_apply,smul_eq_mul]
    rw [hx a v]; ring

def simpleBetaEquiv (i j : Fin n) : simpleLifts b hb i j ≃ₗ[K] simpleForms b hb i j := by
  let m : simpleLifts b hb i j →ₗ[K] simpleForms b hb i j := {
    toFun := fun g => ⟨(litBeta K d).comp g.val,lift_form b hb hs i j g.val g.property⟩
    map_add' := fun x y => Subtype.ext (LinearMap.comp_add ..)
    map_smul' := fun c x => Subtype.ext (LinearMap.comp_smul ..) }
  apply LinearEquiv.ofBijective m
  constructor
  · intro g h e
    have ez : (litBeta K d).comp g.val = (litBeta K d).comp h.val := congrArg Subtype.val e
    have u := simple_beta_existsUnique b hb hs i j ((litBeta K d).comp g.val)
      (lift_form b hb hs i j g.val g.property)
    rw [beta_sum b hb hs] at u
    exact Subtype.ext (u.unique ⟨g.property,rfl⟩ ⟨h.property,ez.symm⟩)
  · intro f
    obtain ⟨g,⟨hg,he⟩,_⟩ := simple_beta_existsUnique b hb hs i j f.val f.property
    rw [beta_sum b hb hs] at he
    exact ⟨⟨g,hg⟩,Subtype.ext he⟩

theorem simpleBetaEquiv_apply (i j : Fin n) (g : simpleLifts b hb i j) :
    (simpleBetaEquiv b hb hs i j g).val =
      ((LinearMap.applyₗ (R:=K) (1:H)).comp (sumIso b hs).toLinearMap).comp g.val := by
  rw [beta_sum b hb hs]; rfl

include b hb hd in
/-- The calculation on simple pairs gives uniqueness term by term for the insertion with R
= B = H*. -/
theorem native_B_ext {G L : Module.End K (Dual K H)}
    (hg : Equivariant (leftAction K H) (rightAction K H) G)
    (hl : Equivariant (leftAction K H) (rightAction K H) L)
    (eq : close G = close L) : G = L := by
  let E := sumIso b hs
  let g := E.symm.toLinearMap.comp (G.comp E.toLinearMap)
  let l := E.symm.toLinearMap.comp (L.comp E.toLinearMap)
  have u : g = l := by
    apply DirectSum.linearMap_ext
    intro i
    let gi : simpleLifts b hb i i := ⟨_,native_term_lift b hb hs G hg i⟩
    let li : simpleLifts b hb i i := ⟨_,native_term_lift b hb hs L hl i⟩
    suffices gi = li from congrArg Subtype.val this
    apply (simpleBetaEquiv b hb hs i i).injective
    apply Subtype.ext
    rw [simpleBetaEquiv_apply,simpleBetaEquiv_apply,beta_sum b hb hs]
    apply LinearMap.ext
    intro v
    change litBeta K d (E.symm (G (E (inclTerm K d i v)))) =
      litBeta K d (E.symm (L (E (inclTerm K d i v))))
    have hβ (x : Dual K H) : litBeta K d (E.symm x) = x 1 := by
      rw [show litBeta K d = _ from (beta_sum b hb hs).symm]
      change E (E.symm x) 1 = x 1
      rw [LinearEquiv.apply_symm_apply]
    rw [hβ,hβ]
    exact LinearMap.congr_fun eq (E (inclTerm K d i v))
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := E.surjective x
  exact E.symm.injective (LinearMap.congr_fun u y)



end LeanK6.TraceBounds.Plank.SurfaceSummands
end
