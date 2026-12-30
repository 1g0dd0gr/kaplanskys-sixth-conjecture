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

public import LeanK6.Rigidity.HarmonicForms.Reductive
public import LeanK6.Rigidity.HarmonicForms.Primitive

@[expose] public section

set_option autoImplicit false

/-! §4.1. Canonical primitives. A function with values in a complex
representation is canonical when it satisfies the harmonic equation after
every equivariant map to a representation with a harmonic metric. For a
semisimple representation every cocycle has a canonical primitive, and it
is unique up to a constant. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

open Form

section Constant
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J}

theorem Affine.const (ρ : Γ →* (E →L[ℝ] E)) (v : E) : K.Affine ρ fun _ => v :=
  ⟨fun _ => contDiffOn_const,fun g => ⟨v-ρ g v,fun _ => (add_sub_cancel _ _).symm⟩⟩

theorem Metric.box_const (M : K.Metric P) (v : E) (p : X) : M.box (fun _ => v) p = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have h₁ : K.slope (fun _ => v) p 0 = 0 := fderiv_const_apply v
  have h₂ : hess (fun _ : K.E => v) 0 = 0 := by simp [hess]
  rw [h₁,h₂]
  change (0 : E)+M.conn.val p 0 (bas K.E k) 0 = 0
  rw [map_zero,add_zero]
end Constant

variable (K) in
/-- Functions which satisfy the harmonic equation after every equivariant map
to a representation with a harmonic metric. -/
def Canon {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : Γ →* Module.End ℂ E) (F : X → E) : Prop :=
  ∀ n (σ : Γ →* Module.End ℂ (Std n)) (M : K.Metric (cpx σ)), M.Flat → ∀ T : E →ₗ[ℂ] Std n,
    (∀ g v, T (ρ g v) = σ g (T v)) → K.Affine (cpx σ).ρ (fun p => T (F p)) ∧
      ∀ p, M.box (fun p => T (F p)) p = 0

section Algebra
variable {E D : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
  {ρ : Γ →* Module.End ℂ E} {τ : Γ →* Module.End ℂ D} {F G : X → E}

theorem Canon.map (hF : K.Canon ρ F) (S : E →ₗ[ℂ] D) (hS : ∀ g v, S (ρ g v) = τ g (S v)) :
    K.Canon τ fun p => S (F p) := fun n σ M hM T hT =>
  hF n σ M hM (T ∘ₗ S) fun g v => by
    change T (S (ρ g v)) = _
    rw [hS,hT]; rfl

theorem Canon.add (hF : K.Canon ρ F) (hG : K.Canon ρ G) : K.Canon ρ fun p => F p+G p := by
  intro n σ M hM T hT
  obtain ⟨a₁,b₁⟩ := hF n σ M hM T hT
  obtain ⟨a₂,b₂⟩ := hG n σ M hM T hT
  have e : (fun p => T (F p+G p)) = fun p => T (F p)+T (G p) := funext fun p => map_add _ _ _
  rw [e]
  exact ⟨a₁.add a₂,fun p => by rw [M.box_add a₁.smooth a₂.smooth,b₁,b₂,add_zero]⟩

theorem Canon.smul (hF : K.Canon ρ F) (r : ℂ) : K.Canon ρ fun p => r • F p :=
  hF.map (r • LinearMap.id) fun g v => (map_smul (ρ g) r v).symm

theorem Canon.sub (hF : K.Canon ρ F) (hG : K.Canon ρ G) : K.Canon ρ fun p => F p-G p := by
  have h := hF.add (hG.smul (-1))
  have e : (fun p => F p+(-1 : ℂ) • G p) = fun p => F p-G p := funext fun p => by
    rw [neg_one_smul,sub_eq_add_neg]
  rwa [e] at h

variable (K ρ) in
theorem Canon.const (v : E) : K.Canon ρ fun _ => v := fun _ _ M _ _ _ =>
  ⟨Affine.const _ _,fun p => M.box_const _ p⟩

theorem Canon.pair {H : X → D} (hF : K.Canon ρ F) (hH : K.Canon τ H) :
    K.Canon (sumRep ρ τ) fun p => (F p,H p) := by
  have h₁ := hF.map (τ := sumRep ρ τ) (LinearMap.inl ℂ E D) fun g v => by
    change (ρ g v,(0 : D)) = (ρ g v,τ g 0)
    rw [map_zero]
  have h₂ := hH.map (τ := sumRep ρ τ) (LinearMap.inr ℂ E D) fun g v => by
    change ((0 : E),τ g v) = (ρ g 0,τ g v)
    rw [map_zero]
  have h := h₁.add h₂
  have e : (fun p => LinearMap.inl ℂ E D (F p)+LinearMap.inr ℂ E D (H p)) = fun p => (F p,H p) :=
    funext fun p => by
      change (F p,(0 : D))+((0 : E),H p) = _
      rw [Prod.mk_add_mk,add_zero,zero_add]
  rwa [e] at h
end Algebra

/-- Solutions of the harmonic equation for a harmonic metric are canonical. -/
theorem Canon.of_box {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [FiniteDimensional ℂ D] {ρ : Γ →* Module.End ℂ D} {M : K.Metric (cpx ρ)} (hM : M.Flat)
    {F : X → D} (hF : K.Affine (cpx ρ).ρ F) (h : ∀ p, M.box F p = 0) : K.Canon ρ F := by
  intro n σ M' hM' T hT
  let S : D →L[ℝ] Std n := LinearMap.toContinuousLinearMap (T.restrictScalars ℝ)
  have hS : ∀ g v, S ((cpx ρ).ρ g v) = (cpx σ).ρ g (S v) := hT
  refine ⟨hF.map S hS,fun p => ?_⟩
  have e := Metric.box_map hM hM' hS hF.smooth p
  rw [h,map_zero] at e
  exact e

variable [Nonempty X]

variable (K) in
/-- Every cocycle with values in a semisimple representation has a canonical primitive. -/
theorem exists_canon : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Γ →* Module.End ℂ E), Semisimple ρ → ∀ z : Γ → E,
      (∀ g h, z (g*h) = ρ g (z h)+z g) → ∃ F : X → E, K.Canon ρ F ∧
        ∀ g p, F (g • p) = ρ g (F p)+z g := by
  refine semisimple_induct (motive := fun E _ _ _ ρ => ∀ z : Γ → E,
      (∀ g h, z (g*h) = ρ g (z h)+z g) → ∃ F : X → E, K.Canon ρ F ∧
        ∀ g p, F (g • p) = ρ g (F p)+z g) ?_ ?_ ?_ ?_
  · intro E _ _ _ _ ρ z _
    exact ⟨fun _ => 0,Canon.const K ρ 0,fun _ _ => Subsingleton.elim _ _⟩
  · intro n ρ h z hz
    obtain ⟨M,hM⟩ := K.exists_flat h
    obtain ⟨F,sF,mF,eF⟩ := M.exists_solution hM (z := z) hz
    exact ⟨F,Canon.of_box hM ⟨sF,fun g => ⟨z g,mF g⟩⟩ eF,mF⟩
  · intro E D _ _ _ _ _ _ ρ σ _ _ h₁ h₂ z hz
    obtain ⟨F,cF,mF⟩ := h₁ (fun g => (z g).1) fun g h => congrArg Prod.fst (hz g h)
    obtain ⟨G,cG,mG⟩ := h₂ (fun g => (z g).2) fun g h => congrArg Prod.snd (hz g h)
    exact ⟨_,cF.pair cG,fun g p => Prod.ext (mF g p) (mG g p)⟩
  · intro E D _ _ _ _ _ _ ρ σ e he h z hz
    have he' : ∀ g x, e.symm (σ g x) = ρ g (e.symm x) := fun g x => by
      rw [LinearEquiv.symm_apply_eq,he,e.apply_symm_apply]
    obtain ⟨F,cF,mF⟩ := h (fun g => e.symm (z g)) fun g h => by rw [hz,map_add,he']
    refine ⟨fun p => e (F p),cF.map e.toLinearMap he,fun g p => ?_⟩
    beta_reduce
    rw [mF,map_add,he,e.apply_symm_apply]

variable (K) in
/-- The equivariant maps to representations with a harmonic metric separate vectors. -/
theorem separate : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Γ →* Module.End ℂ E), Semisimple ρ → ∀ v : E, (∀ n (σ : Γ →* Module.End ℂ (Std n))
      (M : K.Metric (cpx σ)), M.Flat → ∀ T : E →ₗ[ℂ] Std n, (∀ g v, T (ρ g v) = σ g (T v)) →
        T v = 0) → v = 0 := by
  refine semisimple_induct (motive := fun E _ _ _ ρ => ∀ v : E, (∀ n
    (σ : Γ →* Module.End ℂ (Std n)) (M : K.Metric (cpx σ)), M.Flat → ∀ T : E →ₗ[ℂ] Std n,
      (∀ g v, T (ρ g v) = σ g (T v)) → T v = 0) → v = 0) ?_ ?_ ?_ ?_
  · intro E _ _ _ _ ρ v _
    exact Subsingleton.elim _ _
  · intro n ρ h v hv
    obtain ⟨M,hM⟩ := K.exists_flat h
    exact hv (n+1) ρ M hM LinearMap.id fun g v => rfl
  · intro E D _ _ _ _ _ _ ρ σ _ _ h₁ h₂ v hv
    refine Prod.ext (h₁ v.1 fun n τ M hM T hT => ?_) (h₂ v.2 fun n τ M hM T hT => ?_)
    · exact hv n τ M hM (T ∘ₗ LinearMap.fst ℂ E D) fun g x => hT g x.1
    · exact hv n τ M hM (T ∘ₗ LinearMap.snd ℂ E D) fun g x => hT g x.2
  · intro E D _ _ _ _ _ _ ρ σ e he h v hv
    have := h (e.symm v) fun n τ M hM T hT => hv n τ M hM (T ∘ₗ e.symm.toLinearMap) fun g x => by
      change T (e.symm (σ g x)) = τ g (T (e.symm x))
      rw [← hT]
      congr 1
      rw [LinearEquiv.symm_apply_eq,he,e.apply_symm_apply]
    exact (LinearEquiv.map_eq_zero_iff e.symm).mp this

/-- Canonical primitives of the same cocycle differ by a constant. -/
theorem Canon.unique {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {ρ : Γ →* Module.End ℂ E} (hρ : Semisimple ρ) {F G : X → E} (hF : K.Canon ρ F)
    (hG : K.Canon ρ G) {z : Γ → E} (mF : ∀ g p, F (g • p) = ρ g (F p)+z g)
    (mG : ∀ g p, G (g • p) = ρ g (G p)+z g) (x y : X) : F x-F y = G x-G y := by
  have key : (F x-G x)-(F y-G y) = 0 := by
    refine K.separate E ρ hρ _ fun n σ M hM T hT => ?_
    obtain ⟨aff,eq⟩ := (hF.sub hG) n σ M hM T hT
    have r := M.rigid aff.smooth (fun g p => by
      beta_reduce
      rw [mF,mG,add_sub_add_right_eq_sub,← map_sub,hT]; rfl) eq x y
    rw [map_sub]
    exact sub_eq_zero.mpr r
  have e : F x-F y-(G x-G y) = (F x-G x)-(F y-G y) := by abel
  exact sub_eq_zero.mp (e.trans key)

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
