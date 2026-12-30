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

public import LeanK6.SphereIntegrality.Arithmetic.Specialization
public import LeanK6.SphereIntegrality.Arithmetic.Character
public import LeanK6.SphereIntegrality.Arithmetic.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Full irreducibility and integral traces give a single model over a
number field, and the model gives a projective integral form. -/
noncomputable section
namespace LeanK6.SphereModel
open Module
open LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open LeanK6.PeriodMaps.Constituent
open LeanK6.PeriodMaps.Constituent.Extension
open scoped Matrix Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 4100
set_option synthInstance.maxHeartbeats 120000

variable {G : Type} [Group G]
section Representation
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

theorem irred_of_full {n : ℕ} (b : Basis (Fin n) ℂ V)
    (B : G →* Matrix (Fin n) (Fin n) ℂ)
    (full : Submodule.span ℂ (Set.range B) = ⊤) :
    Irreducible ((Matrix.toLinAlgEquiv b).toMonoidHom.comp B) := by
  intro W s ne
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨f,hf⟩ := dual_vector (K := ℂ) x (fun h => hx₀ h)
  apply top_unique
  intro y _
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] V :=
    (LinearMap.applyₗ (R:=ℂ) x).comp (Matrix.toLinAlgEquiv b).toLinearMap
  have ub : Submodule.span ℂ (Set.range B) ≤ W.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact s g x hx
  have h := ub (show LinearMap.toMatrixAlgEquiv b (f.smulRight y) ∈
    Submodule.span ℂ (Set.range B) by rw [full]; exact Submodule.mem_top)
  change (Matrix.toLinAlgEquiv b (LinearMap.toMatrixAlgEquiv b (f.smulRight y))) x ∈ W at h
  simpa only [Matrix.toLinAlgEquiv_toMatrixAlgEquiv, LinearMap.smulRight_apply,hf,one_smul] using h

theorem number_field_of_algebraic_traces [Group.FG G] (τ : G →* End ℂ V) (irr : Irreducible τ)
    (int : ∀ g, IsAlgebraic ℚ (LinearMap.trace ℂ V (τ g))) :
    let n := Module.finrank ℂ V
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (ι : F →+* ℂ)
      (B : G →* Matrix (Fin n) (Fin n) F) (e : (Fin n → ℂ) ≃ₗ[ℂ] V),
      (∀ g x, τ g (e x) = e (((B g).map ι) *ᵥ x)) ∧
      (∀ g, ι (Matrix.trace (B g)) = LinearMap.trace ℂ V (τ g)) ∧
      Submodule.span F (Set.range B) = ⊤ := by
  classical
  obtain ⟨S,sg,sf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  letI : Finite S := sf
  let gen : S → G := Subtype.val
  have hs : Subgroup.closure (Set.range gen) = ⊤ := by
    change Subgroup.closure (Set.range (Subtype.val : S → G)) = ⊤
    rwa [Subtype.range_coe]
  let r := word (signed gen)
  have hr : Function.Surjective r := signed_surj gen hs
  obtain ⟨P⟩ := Bridge.TraceMatrices.plate (V:=V) τ irr
  let n := Module.finrank ℂ V
  letI : NeZero n := ⟨(Module.finrank_pos (R:=ℂ) (M:=V)).ne'⟩
  let b := Module.finBasis ℂ V
  let m := LinearMap.toMatrixAlgEquiv b
  let A := m.toMonoidHom.comp τ
  choose w hw using (fun t : P.I => hr (P.a t))
  let c (i j : Fin n) (t : P.I) := P.b.repr (m.symm (Matrix.single i j 1)) t
  have test (i j : Fin n) : (∑ t, c i j t • A (r (w t))) = Matrix.single i j 1 := by
    have e := congrArg (fun x : End ℂ V => m x) (P.b.sum_repr (m.symm (Matrix.single i j 1)))
    simp only [map_sum,map_smul,AlgEquiv.apply_symm_apply] at e
    simpa only [c,A,MonoidHom.comp_apply,hw,P.hit] using! e
  have tr' (g : G) : IsAlgebraic ℚ (Matrix.trace (A g)) :=
    by
      simpa only [LinearMap.trace_eq_matrix_trace ℂ b] using! int g
  obtain ⟨F,f,nf,ι,B,t,full,fullC⟩ := matrices_from_words A (signed gen) hr w c test tr'
  let D := ι.mapMatrix.toMonoidHom.comp B
  let θ := (Matrix.toLinAlgEquiv b).toMonoidHom.comp D
  have sim : Irreducible θ := irred_of_full b D fullC
  have tr : ∀ g, LinearMap.trace ℂ V (θ g) = LinearMap.trace ℂ V (τ g) := by
    intro g
    change LinearMap.trace ℂ V (θ g) = LinearMap.trace ℂ V (τ g)
    rw [LinearMap.trace_eq_matrix_trace ℂ b,LinearMap.trace_eq_matrix_trace ℂ b]
    change Matrix.trace (m (θ g)) = Matrix.trace (A g)
    rw [show m (θ g) = (B g).map ι from m.apply_symm_apply _,← AddMonoidHom.map_trace]
    exact t g
  obtain ⟨d, hd⟩ := same_character θ τ sim irr tr
  have trace_read (g : G) : ι (Matrix.trace (B g)) = LinearMap.trace ℂ V (τ g) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    exact t g
  refine ⟨F,f,nf,ι,B,b.equivFun.symm.trans d,?_,trace_read,full⟩
  intro g x
  change τ g (d (b.equivFun.symm x)) =
    d (b.equivFun.symm (((B g).map ι) *ᵥ x))
  rw [← hd]
  apply congrArg d
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  rw [Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b (θ g) (b.equivFun.symm x)]
  change m (θ g) *ᵥ ((b.repr (b.equivFun.symm x)) : Fin n → ℂ) = _
  rw [← Basis.equivFun_apply]
  rw [LinearEquiv.apply_symm_apply,show m (θ g) = (B g).map ι from m.apply_symm_apply _]

end Representation

open LeanK6.PeriodMaps.Sphere.LocalSystems
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

theorem number_field_of_integral_traces [Group.FG G] (τ : G →* End ℂ V) (irr : Irreducible τ)
    (int : ∀ g, IsIntegral ℤ (LinearMap.trace ℂ V (τ g))) :
    Common.Model τ := by
  obtain ⟨F,f,nf,ι,B,e,act,tr,full⟩ := number_field_of_algebraic_traces τ irr
    (fun g => (IsIntegral.tower_top (A:=ℚ) (int g)).isAlgebraic)
  refine ⟨F,f,nf,ι,_,B,e,act,fun g => ?_,full⟩
  apply (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp
  change IsIntegral ℤ (ι (Matrix.trace (B g)))
  rw [tr]
  exact int g

theorem projective_of_integral_traces [Group.FG G] (τ : G →* End ℂ V)
    (irr : Irreducible τ) (h : ∀ g, IsIntegral ℤ (LinearMap.trace ℂ V (τ g))) :
    Common.ProjectiveForm τ :=
  Common.Model.projective (number_field_of_integral_traces τ irr h)

theorem number_field [Group.FG G] (τ : G →* End ℂ V) (irr : Irreducible τ)
    (int : ∀ g, IsIntegral ℤ (τ g)) : Common.Model τ := by
  apply number_field_of_integral_traces τ irr
  intro g
  let b := Module.finBasis ℂ V
  let m := LinearMap.toMatrixAlgEquiv b
  haveI : NeZero (Module.finrank ℂ V) := ⟨Module.finrank_pos.ne'⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  exact trace_integral (m (τ g)) ((int g).map m.toRingEquiv.toRingHom.toIntAlgHom)

end LeanK6.SphereModel
end
