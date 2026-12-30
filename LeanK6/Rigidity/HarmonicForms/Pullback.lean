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

public import LeanK6.Rigidity.HarmonicForms.Canon

@[expose] public section

set_option autoImplicit false

/-! §4.1. Pullback along equivariant holomorphic maps. Harmonic metrics
and solutions of the harmonic equation are pluriharmonic, and this
property is stable under pullback. Hence the pullback of a semisimple
representation is semisimple and the pullback of a canonical primitive is
canonical. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X Γ' X' Γ'' X'' : Type} [Group Γ] [MulAction Γ X] [Group Γ'] [MulAction Γ' X']
  [Group Γ''] [MulAction Γ'' X''] {K : ClosedHermitianForm Γ X} {K' : ClosedHermitianForm Γ' X'} {K'' : ClosedHermitianForm Γ'' X''}

open Form

variable (K K') in
/-- Holomorphic maps, read in the normal charts. -/
def Hol (f : X → X') : Prop := ∀ p, ∃ φ : K.E → K'.E, ContDiffAt ℂ ∞ φ 0 ∧ φ 0 = 0 ∧
  ∀ᶠ z in 𝓝 0, f (K.c p z) = K'.c (f p) (φ z)

theorem Hol.comp {f : X → X'} {g : X' → X''} (hf : Hol K K' f) (hg : Hol K' K'' g) :
    Hol K K'' fun p => g (f p) := fun p => by
  obtain ⟨φ,sφ,φ0,eφ⟩ := hf p
  obtain ⟨ψ,sψ,ψ0,eψ⟩ := hg (f p)
  refine ⟨ψ ∘ φ,ContDiffAt.comp 0 (by rw [φ0]; exact sψ) sφ,?_,?_⟩
  · rw [Function.comp_apply,φ0,ψ0]
  · have c : Tendsto φ (𝓝 0) (𝓝 0) := by
      have := sφ.continuousAt
      rwa [ContinuousAt,φ0] at this
    filter_upwards [eφ,c.eventually eψ] with z h₁ h₂
    rw [h₁,h₂]; rfl

/-- A holomorphic map near every point of a chart. -/
theorem Hol.at_chart {f : X → X'} (hf : Hol K K' f) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) : ∃ χ : K.E → K'.E, ContDiffAt ℂ ∞ χ x ∧ χ x = 0 ∧
      ∀ᶠ z in 𝓝 x, f (K.c p z) = K'.c (f (K.c p x)) (χ z) := by
  obtain ⟨φ,sφ,φ0,eφ⟩ := hf (K.c p x)
  have h0 := centre_mem (K := K) (K.c p x)
  obtain ⟨ψ,N,oN,xN,-,ψx,sψ,-,eq,-⟩ := K.change (K.c p x) p 1 0 h0 x hx (by
    rw [K.centre,one_smul])
  have hψ : ContDiffAt ℂ ∞ ψ x := sψ.contDiffAt (oN.mem_nhds xN)
  refine ⟨φ ∘ ψ,ContDiffAt.comp x (by rw [ψx]; exact sφ) hψ,?_,?_⟩
  · rw [Function.comp_apply,ψx,φ0]
  · have c : Tendsto ψ (𝓝 x) (𝓝 0) := by
      have := hψ.continuousAt
      rwa [ContinuousAt,ψx] at this
    filter_upwards [oN.mem_nhds xN,c.eventually eφ] with z h₁ h₂
    rw [eq z h₁,one_smul,h₂]; rfl

theorem Hol.smooth {f : X → X'} (hf : Hol K K' f) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u : X' → V} (hu : K'.Smooth u) : K.Smooth fun p => u (f p) := by
  intro p x hx
  obtain ⟨χ,sχ,χx,e⟩ := hf.at_chart p hx
  have h₁ := (hu.at (f (K.c p x)) (x := χ x) (by rw [χx]; exact centre_mem _)).comp x
    (sχ.restrict_scalars ℝ)
  refine (h₁.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e] with z hz
  rw [hz]; rfl

section Metric
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

/-- The pullback of a representation with its dual. -/
def pullPair (P : Pair Γ' J) (θ : Γ →* Γ') : Pair Γ J where
  ρ := P.ρ.comp θ
  ρ' := P.ρ'.comp θ
  lin g v := P.lin (θ g) v
  lin' g v := P.lin' (θ g) v
  dual g v w := P.dual (θ g) v w

variable {P : Pair Γ' J} {θ : Γ →* Γ'} {f : X → X'} (hf : Hol K K' f)
  (eq : ∀ g p, f (g • p) = θ g • f p) (M : K'.Metric P)

theorem pull_twist (g : Γ) (B : Form J) : (pullPair P θ).twist g B = P.twist (θ g) B := by
  refine ext_form fun v => ?_
  rw [Pair.twist_form,Pair.twist_form]
  change ⟪op B (P.ρ (θ g⁻¹) v),P.ρ (θ g⁻¹) v⟫ = _
  rw [map_inv]

/-- The pullback of a metric. -/
def Metric.pull : K.Metric (pullPair P θ) where
  H p := M.H (f p)
  smooth := hf.smooth M.smooth
  pos p := M.pos (f p)
  equiv g p := by rw [eq,M.equiv,pull_twist]

/-- The connection of the pullback. -/
theorem Metric.pull_conn (p : X) {φ : K.E → K'.E} (sφ : ContDiffAt ℂ ∞ φ 0) (φ0 : φ 0 = 0)
    (e : ∀ᶠ z in 𝓝 0, f (K.c p z) = K'.c (f p) (φ z)) :
    ∀ᶠ z in 𝓝 0, ∀ w, (M.pull hf eq).conn.val p z w =
      M.conn.val (f p) (φ z) (fderiv ℝ φ z w) := by
  have c : Tendsto φ (𝓝 0) (𝓝 0) := by
    have := sφ.continuousAt
    rwa [ContinuousAt,φ0] at this
  have n₁ := c.eventually (isOpen_ball.mem_nhds (centre_mem (K := K') (f p)))
  have n₂ := (sφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [n₁,n₂,e.eventually_nhds] with z h₁ h₂ h₃ w
  have e' : (M.pull hf eq).chart p =ᶠ[𝓝 z] M.chart (f p) ∘ φ := by
    filter_upwards [h₃] with y hy
    change M.H (f (K.c p y)) = M.H (K'.c (f p) (φ y))
    rw [hy]
  have d₁ : HasFDerivAt φ (fderiv ℝ φ z) z :=
    ((h₂.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (M.chart (f p)) (fderiv ℝ (M.chart (f p)) (φ z)) (φ z) :=
    ((M.smooth.at (f p) h₁).differentiableAt (by simp)).hasFDerivAt
  change logd ((M.pull hf eq).chart p) z w = logd (M.chart (f p)) (φ z) (fderiv ℝ φ z w)
  rw [logd_apply,logd_apply,e'.fderiv_eq,(d₂.comp z d₁).fderiv,e'.self_of_nhds]
  rfl

/-- The pullback of a harmonic metric is harmonic. -/
theorem Metric.pull_flat (hM : M.Flat) : (M.pull hf eq).Flat := fun p => by
  obtain ⟨φ,sφ,φ0,e⟩ := hf p
  have h0 := centre_mem (K := K') (f p)
  have l : ∀ v w, lev ((M.pull hf eq).conn.val p) 0 v w = 0 := fun v w => by
    have h := lev_change (F := M.conn.val (f p)) (F' := (M.pull hf eq).conn.val p)
      (κ := ContinuousLinearMap.id ℝ (E →L[ℝ] E)) sφ (by rw [φ0]; exact M.conn.diff (f p) h0)
      (M.pull_conn hf eq p sφ φ0 e) v w
    rw [φ0,M.pluri hM] at h
    exact h
  have t := lev_trace ((M.pull hf eq).conn.val p) 0 (frame_one (W := K.E))
  rw [Finset.sum_eq_zero fun k _ => l _ _] at t
  exact (smul_eq_zero.mp t.symm).resolve_left two_ne_zero

include hf eq in
/-- The pullback of an affine function. -/
theorem Affine.pull {F : X' → E} (hF : K'.Affine P.ρ F) :
    K.Affine (pullPair P θ).ρ fun p => F (f p) :=
  ⟨hf.smooth hF.smooth,fun g => by
    obtain ⟨c,hc⟩ := hF.move (θ g)
    exact ⟨c,fun p => by rw [eq,hc]; rfl⟩⟩

/-- The pullback of a solution of the harmonic equation is a solution. -/
theorem Metric.pull_box (hM : M.Flat) {F : X' → E} (hF : K'.Affine P.ρ F)
    (h : ∀ p, M.box F p = 0) (p : X) : (M.pull hf eq).box (fun p => F (f p)) p = 0 := by
  obtain ⟨φ,sφ,φ0,e⟩ := hf p
  have h0 := centre_mem (K := K') (f p)
  have c : Tendsto φ (𝓝 0) (𝓝 0) := by
    have := sφ.continuousAt
    rwa [ContinuousAt,φ0] at this
  have n₁ := c.eventually (isOpen_ball.mem_nhds h0)
  have n₂ := (sφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have es : ∀ᶠ z in 𝓝 0, ∀ w, K.slope (fun p => F (f p)) p z w =
      ContinuousLinearMap.id ℝ E (K'.slope F (f p) (φ z) (fderiv ℝ φ z w)) := by
    filter_upwards [n₁,n₂,e.eventually_nhds] with z h₁ h₂ h₃ w
    have e' : (fun x => F (f (K.c p x))) =ᶠ[𝓝 z] (fun x => F (K'.c (f p) x)) ∘ φ := by
      filter_upwards [h₃] with y hy
      rw [hy]; rfl
    have d₁ : HasFDerivAt φ (fderiv ℝ φ z) z :=
      ((h₂.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt (fun x => F (K'.c (f p) x)) (K'.slope F (f p) (φ z)) (φ z) :=
      ((hF.smooth.at (f p) h₁).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (fun x => F (f (K.c p x))) z w = _
    rw [e'.fderiv_eq,(d₂.comp z d₁).fderiv]; rfl
  refine (M.pull hf eq).box_of_pluri fun v w => ?_
  have t := hop_change (Q := M.conn.val (f p)) (Q' := (M.pull hf eq).conn.val p) sφ
    (by rw [φ0]; exact hF.d.diff (f p) h0) es
    (fun w u => by rw [(M.pull_conn hf eq p sφ φ0 e).self_of_nhds]; rfl) v w
  rw [φ0,M.affine_pluri hM hF h] at t
  exact t
end Metric

section Complex
variable {θ : Γ →* Γ'} {f : X → X'} (hf : Hol K K' f) (eq : ∀ g p, f (g • p) = θ g • f p)

theorem pull_cpx {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
    (ρ : Γ' →* Module.End ℂ D) : pullPair (cpx ρ) θ = cpx (ρ.comp θ) := by
  have h₁ : (pullPair (cpx ρ) θ).ρ = (cpx (ρ.comp θ)).ρ := rfl
  have h₂ : (pullPair (cpx ρ) θ).ρ' = (cpx (ρ.comp θ)).ρ' := by
    refine MonoidHom.ext fun g => ?_
    change ContinuousLinearMap.adjoint (reals ρ (θ g)⁻¹) =
      ContinuousLinearMap.adjoint (reals (ρ.comp θ) g⁻¹)
    congr 1
    refine ContinuousLinearMap.ext fun v => ?_
    change ρ ((θ g)⁻¹) v = ρ (θ g⁻¹) v
    rw [map_inv θ g]
  exact Pair.ext h₁ h₂

include hf eq in
/-- Harmonic metrics and their solutions after pullback. -/
theorem exists_pull {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [FiniteDimensional ℂ D] (ρ : Γ' →* Module.End ℂ D) {M : K'.Metric (cpx ρ)} (hM : M.Flat) :
    ∃ M' : K.Metric (cpx (ρ.comp θ)), M'.Flat ∧ ∀ F : X' → D, K'.Affine (cpx ρ).ρ F →
      (∀ p, M.box F p = 0) → K.Affine (cpx (ρ.comp θ)).ρ (fun p => F (f p)) ∧
        ∀ p, M'.box (fun p => F (f p)) p = 0 := by
  rw [← pull_cpx]
  exact ⟨M.pull hf eq,M.pull_flat hf eq hM,fun F hF h =>
    ⟨hF.pull hf eq,M.pull_box hf eq hM hF h⟩⟩

variable [Nonempty X] [Nonempty X']

include hf eq in
/-- The pullback of a semisimple representation is semisimple. -/
theorem pull_semisimple : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Γ' →* Module.End ℂ E), Semisimple ρ → Semisimple (ρ.comp θ) := by
  refine semisimple_induct (motive := fun E _ _ _ ρ => Semisimple (ρ.comp θ)) ?_ ?_ ?_ ?_
  · intro E _ _ _ _ ρ W _
    exact ⟨⊤,by rw [Subsingleton.elim W ⊥]; exact isCompl_bot_top,fun _ _ _ => Submodule.mem_top⟩
  · intro n ρ h
    obtain ⟨M,hM⟩ := K'.exists_flat h
    obtain ⟨M',hM',-⟩ := exists_pull hf eq ρ hM
    exact reductive hM'
  · intro E D _ _ _ _ _ _ ρ σ _ _ h₁ h₂
    exact h₁.sum h₂
  · intro E D _ _ _ _ _ _ ρ σ e he h
    exact h.transport e fun g x => he (θ g) x

include hf eq in
/-- The pullback of a canonical primitive is canonical. -/
theorem pull_canon : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Γ' →* Module.End ℂ E), Semisimple ρ → ∀ F : X' → E, K'.Canon ρ F →
      K.Canon (ρ.comp θ) fun p => F (f p) := by
  refine semisimple_induct (motive := fun E _ _ _ ρ => ∀ F : X' → E, K'.Canon ρ F →
    K.Canon (ρ.comp θ) fun p => F (f p)) ?_ ?_ ?_ ?_
  · intro E _ _ _ _ ρ F _
    have : (fun p => F (f p)) = fun _ => (0 : E) := funext fun p => Subsingleton.elim _ _
    rw [this]; exact Canon.const K _ 0
  · intro n ρ h F hF
    obtain ⟨M,hM⟩ := K'.exists_flat h
    obtain ⟨M',hM',b⟩ := exists_pull hf eq ρ hM
    obtain ⟨aff,e⟩ := hF (n+1) ρ M hM LinearMap.id fun g v => rfl
    obtain ⟨aff',e'⟩ := b F aff e
    exact Canon.of_box hM' aff' e'
  · intro E D _ _ _ _ _ _ ρ σ _ _ h₁ h₂ F hF
    have c₁ := h₁ _ (hF.map (τ := ρ) (LinearMap.fst ℂ E D) fun g v => rfl)
    have c₂ := h₂ _ (hF.map (τ := σ) (LinearMap.snd ℂ E D) fun g v => rfl)
    exact c₁.pair c₂
  · intro E D _ _ _ _ _ _ ρ σ e he h F hF
    have he' : ∀ g x, e.symm (σ g x) = ρ g (e.symm x) := fun g x => by
      rw [LinearEquiv.symm_apply_eq,he,e.apply_symm_apply]
    have c := h _ (hF.map (τ := ρ) e.symm.toLinearMap he')
    have c' := c.map (τ := σ.comp θ) e.toLinearMap fun g v => he (θ g) v
    have : (fun p => e.toLinearMap (e.symm.toLinearMap (F (f p)))) = fun p => F (f p) :=
      funext fun p => e.apply_symm_apply _
    rwa [this] at c'
end Complex

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
