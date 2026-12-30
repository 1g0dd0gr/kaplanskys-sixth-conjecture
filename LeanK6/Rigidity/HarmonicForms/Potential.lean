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

public import LeanK6.Rigidity.HarmonicForms.Weight
public import LeanK6.Rigidity.HarmonicForms.Pullback

@[expose] public section

set_option autoImplicit false

/-! §4.1. Primitives of closed one-forms with values in a representation,
and the pullback of iterated extensions along equivariant holomorphic
maps. The primitives of the weight form are the integrals which are used
in the pentagon. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X Γ' X' : Type} [Group Γ] [MulAction Γ X] [Group Γ'] [MulAction Γ' X']
  {K : ClosedHermitianForm Γ X} {K' : ClosedHermitianForm Γ' X'}

/-- Primitives of a one-form, read in the normal charts. -/
structure Primitive {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ → V →L[ℝ] V}
    (F : K.Field σ) (β : X → V) : Prop where
  smooth : K.Smooth β
  slope : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), K.slope β p x = F.val p x

variable (K) in
/-- Every closed one-form with values in a representation has a primitive. -/
def Exact : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (σ : Γ →* (V →L[ℝ] V)) (F : K.Field fun g => σ g),
    (∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w, fderiv ℝ (F.val p) x v w = fderiv ℝ (F.val p) x w v) →
      ∃ β : X → V, Primitive F β

section Primitive
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ →* (V →L[ℝ] V)}
  {F : K.Field fun g => σ g} {β β' : X → V}

/-- Primitives are unique up to a constant. -/
theorem Primitive.unique (h : Primitive F β) (h' : Primitive F β') (x y : X) :
    β x-β y = β' x-β' y := by
  have s : K.Smooth fun p => β p-β' p := fun p => (h.smooth p).sub (h'.smooth p)
  have c := constant s (fun p => by
    have h0 := centre_mem (K := K) p
    refine (Coef.slope_sub h.smooth h'.smooth p h0).trans ?_
    rw [h.slope p 0 h0,h'.slope p 0 h0,sub_self]) x y
  exact sub_eq_sub_iff_sub_eq_sub.mp c

/-- A primitive transforms by an affine action. -/
theorem Primitive.affine (h : Primitive F β) : K.Affine σ β := by
  refine ⟨h.smooth,fun g => ?_⟩
  rcases isEmpty_or_nonempty X with i | ⟨⟨p₀⟩⟩
  · exact ⟨0,fun p => i.elim p⟩
  have s₁ : K.Smooth fun p => β (g • p) := h.smooth.translate g
  have s₂ : K.Smooth fun p => σ g (β p) := h.smooth.map (σ g)
  refine ⟨β (g • p₀)-σ g (β p₀),fun p => ?_⟩
  have c := constant (u := fun p => β (g • p)-σ g (β p)) (fun p => (s₁ p).sub (s₂ p)) (fun p => by
    have h0 := centre_mem (K := K) p
    refine (Coef.slope_sub s₁ s₂ p h0).trans (sub_eq_zero.mpr ?_)
    rw [slope_map (σ g) h.smooth p h0,h.slope p 0 h0]
    have h0' := centre_mem (K := K) (g • p)
    obtain ⟨φ,N,oN,yN,-,φy,sφ,-,eq,-⟩ := K.change (g • p) p g⁻¹ 0 h0' 0 h0 (by
      rw [K.centre,K.centre,inv_smul_smul])
    have nφ : ∀ᶠ z in 𝓝 (0 : K.E), ContDiffAt ℂ ∞ φ z := by
      filter_upwards [oN.mem_nhds yN] with z hz using sφ.contDiffAt (oN.mem_nhds hz)
    have eq' : ∀ᶠ z in 𝓝 (0 : K.E), K.c p z = g⁻¹ • K.c (g • p) (φ z) := by
      filter_upwards [oN.mem_nhds yN] with z hz using eq z hz
    have m : φ 0 ∈ ball (0 : K.E) (K.r (g • p)) := by rw [φy]; exact h0'
    refine ContinuousLinearMap.ext fun w => ?_
    have law := F.law (g • p) p g⁻¹ 0 h0 φ nφ m eq' w
    have d₁ : HasFDerivAt φ (fderiv ℝ φ 0) 0 :=
      ((nφ.self_of_nhds.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt (fun x => β (K.c (g • p) x)) (K.slope β (g • p) (φ 0)) (φ 0) :=
      ((h.smooth.at _ m).differentiableAt (by simp)).hasFDerivAt
    have e : (fun z => β (g • K.c p z)) =ᶠ[𝓝 0] (fun x => β (K.c (g • p) x)) ∘ φ := by
      filter_upwards [eq'] with z hz
      rw [hz,smul_inv_smul]; rfl
    change fderiv ℝ (fun z => β (g • K.c p z)) 0 w = σ g (F.val p 0 w)
    rw [e.fderiv_eq,(d₂.comp 0 d₁).fderiv,h.slope _ _ m,law,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,
      map_one]
    rfl) p p₀
  rw [← c]; abel
end Primitive

/-- One-forms at a point of a chart, from their values at the centre of the chart at this
point. -/
theorem exists_centre (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    ∃ A : K.E →L[ℝ] K.E, (∀ v, A (turn K.E v) = turn K.E (A v)) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (σ : Γ → V →L[ℝ] V) (F : K.Field σ),
        (∀ v, σ 1 v = v) → ∀ v, F.val p x v = F.val (K.c p x) 0 (A v) := by
  have h0 := centre_mem (K := K) (K.c p x)
  obtain ⟨φ,N,oN,xN,-,φx,sφ,-,eq,-⟩ := K.change (K.c p x) p 1 0 h0 x hx (by
    rw [K.centre,one_smul])
  have nφ : ∀ᶠ z in 𝓝 x, ContDiffAt ℂ ∞ φ z := by
    filter_upwards [oN.mem_nhds xN] with z hz using sφ.contDiffAt (oN.mem_nhds hz)
  have eq' : ∀ᶠ z in 𝓝 x, K.c p z = (1 : Γ) • K.c (K.c p x) (φ z) := by
    filter_upwards [oN.mem_nhds xN] with z hz using eq z hz
  refine ⟨fderiv ℝ φ x,fderiv_turn nφ.self_of_nhds,fun V _ _ σ F h1 v => ?_⟩
  rw [F.law (K.c p x) p 1 x hx φ nφ (by rw [φx]; exact h0) eq' v,h1,φx]

section Pull
variable {f : X → X'} {θ : Γ →* Γ'}

/-- The derivative at the centre of a pullback. -/
theorem slope_pull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : X' → V}
    (hu : K'.Smooth u) {p : X} {φ : K.E → K'.E} (sφ : ContDiffAt ℂ ∞ φ 0) (φ0 : φ 0 = 0)
    (e : ∀ᶠ z in 𝓝 0, f (K.c p z) = K'.c (f p) (φ z)) (v : K.E) :
    K.slope (fun p => u (f p)) p 0 v = K'.slope u (f p) 0 (fderiv ℝ φ 0 v) := by
  have e' : (fun x => u (f (K.c p x))) =ᶠ[𝓝 0] (fun x => u (K'.c (f p) x)) ∘ φ := by
    filter_upwards [e] with y hy
    rw [hy]; rfl
  have d₁ : HasFDerivAt φ (fderiv ℝ φ 0) 0 :=
    ((sφ.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (fun x => u (K'.c (f p) x)) (K'.slope u (f p) 0) (φ 0) := by
    rw [φ0]
    exact ((hu.at (f p) (centre_mem _)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (fun x => u (f (K.c p x))) 0 v = _
  rw [e'.fderiv_eq,(d₂.comp 0 d₁).fderiv]; rfl

variable (f) in
/-- A one-form is the pullback of another one. -/
def Pulls {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ' : Γ' → V →L[ℝ] V}
    {σ : Γ → V →L[ℝ] V} (F' : K'.Field σ') (F : K.Field σ) : Prop :=
  ∀ (p : X) (φ : K.E → K'.E), ContDiffAt ℂ ∞ φ 0 → φ 0 = 0 →
    (∀ᶠ z in 𝓝 0, f (K.c p z) = K'.c (f p) (φ z)) →
      ∀ v, F.val p 0 v = F'.val (f p) 0 (fderiv ℝ φ 0 v)

theorem homAct_pull {a b : ℕ} (ρ₁ : Γ' →* Module.End ℂ (Std a)) (ρ₂ : Γ' →* Module.End ℂ (Std b))
    (g : Γ) : homAct (ρ₁.comp θ) (ρ₂.comp θ) g = homAct ρ₁ ρ₂ (θ g) := by
  refine ContinuousLinearMap.ext fun A => Ho.ext fun v => ?_
  change ρ₂ (θ g) (A.fn (ρ₁ (θ g⁻¹) v)) = ρ₂ (θ g) (A.fn (ρ₁ (θ g)⁻¹ v))
  rw [map_inv]

variable (hf : Hol K K' f) (eq : ∀ g p, f (g • p) = θ g • f p)
  {n : ℕ} {ρ : Γ' →* Module.End ℂ (Std n)}

include hf eq in
/-- The pullback of a primitive transforms by an affine action. -/
theorem affine_pull {β : X' → Ho n n} (h : K'.Affine (homAct ρ ρ) β) :
    K.Affine (homAct (ρ.comp θ) (ρ.comp θ)) fun p => β (f p) :=
  ⟨hf.smooth h.smooth,fun g => by
    obtain ⟨c,hc⟩ := h.move (θ g)
    exact ⟨c,fun p => by rw [eq,hc,homAct_pull]⟩⟩

include hf eq in
/-- Primitives give the pullback of closed forms. -/
theorem exists_pulled (ex : Exact K') (V' : K'.Loc ρ) :
    ∃ V : K.Loc (ρ.comp θ), Pulls f V'.form V.form := by
  obtain ⟨β,hβ⟩ := ex _ (homAct ρ ρ) V'.form V'.closed
  have A := affine_pull hf eq hβ.affine
  exact ⟨⟨A.d,fun p x hx v w => hess_symm (at_two isOpen_ball (A.smooth p) hx) v w⟩,
    fun p φ sφ φ0 e v => (slope_pull hβ.smooth sφ φ0 e v).trans (by
      rw [hβ.slope (f p) 0 (centre_mem _)])⟩

include hf eq in
/-- The pullback of a harmonic metric with its connection. -/
theorem exists_pull_conn {M : K'.Metric (cpx ρ)} (hM : M.Flat) :
    ∃ M' : K.Metric (cpx (ρ.comp θ)), M'.Flat ∧ Pulls f M.conn M'.conn := by
  rw [← pull_cpx]
  exact ⟨M.pull hf eq,M.pull_flat hf eq hM,fun p φ sφ φ0 e v => by
    rw [(M.pull_conn hf eq p sφ φ0 e).self_of_nhds v,φ0]⟩

theorem homAct_one {a b : ℕ} (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b))
    (A : Ho a b) : homAct ρ₁ ρ₂ 1 A = A := by rw [map_one]; rfl

variable {ε : ℂ}

section Arrow
variable {a b : ℕ} {ρ₁ : Γ' →* Module.End ℂ (Std a)} {ρ₂ : Γ' →* Module.End ℂ (Std b)}
  {V₁' : K'.Loc ρ₁} {V₂' : K'.Loc ρ₂} {V₁ : K.Loc (ρ₁.comp θ)} {V₂ : K.Loc (ρ₂.comp θ)}
  (h₁ : Pulls f V₁'.form V₁.form) (h₂ : Pulls f V₂'.form V₂.form)

/-- The pullback of a flat family of maps. -/
def Arrow.pull (t : Arrow ε V₁' V₂') : Arrow ε V₁ V₂ where
  t p := t.t (f p)
  smooth := hf.smooth t.smooth
  equiv g p := by rw [eq,t.equiv,homAct_pull]
  flat p x hx v := by
    have aff : K.Affine (homAct (ρ₁.comp θ) (ρ₂.comp θ)) fun p => t.t (f p) :=
      Affine.of_equiv (hf.smooth t.smooth) fun g p => by rw [eq,t.equiv,homAct_pull]
    obtain ⟨A,hA,c⟩ := exists_centre p hx
    obtain ⟨φ,sφ,φ0,e⟩ := hf (K.c p x)
    have s : ∀ v, K.slope (fun p => t.t (f p)) p x v =
        K'.slope t.t (f (K.c p x)) 0 (fderiv ℝ φ 0 (A v)) := fun v =>
      (c _ _ aff.d (homAct_one _ _) v).trans (slope_pull t.smooth sφ φ0 e _)
    have e₁ := (c _ _ V₁.form (homAct_one _ _) v).trans (h₁ _ φ sφ φ0 e _)
    have e₂ := (c _ _ V₂.form (homAct_one _ _) v).trans (h₂ _ φ sφ φ0 e _)
    have k := t.flat (f (K.c p x)) 0 (centre_mem _) (fderiv ℝ φ 0 (A v))
    rw [K'.centre,← fderiv_turn sφ,← hA] at k
    rw [s,s,e₁,e₂]
    exact k
end Arrow

include hf eq in
/-- The pullback of an iterated extension. -/
theorem Good.pull (ex : Exact K') {V' : K'.Loc ρ} (g : Good K' ε V') :
    ∀ V : K.Loc (ρ.comp θ), Pulls f V'.form V.form → Good K ε V := by
  induction g with
  | flat V' M hM h =>
    intro V hV
    obtain ⟨M',hM',c'⟩ := exists_pull_conn hf eq hM
    refine .flat V M' hM' fun p x hx v => ?_
    obtain ⟨A,hA,c⟩ := exists_centre p hx
    obtain ⟨φ,sφ,φ0,e⟩ := hf (K.c p x)
    rw [c _ _ V.form (homAct_one _ _) v,hV _ φ sφ φ0 e,h _ 0 (centre_mem _),
      c _ _ M'.conn (fun v => conj_one v) (turn K.E v),c' _ φ sφ φ0 e,hA,fderiv_turn sφ]
  | ext V₁' V' V₂' i q s r i₀ hi q₀ hq ri qs sum g₁ g₂ ih₁ ih₂ =>
    intro V hV
    obtain ⟨V₁,h₁⟩ := exists_pulled hf eq ex V₁'
    obtain ⟨V₂,h₂⟩ := exists_pulled hf eq ex V₂'
    exact .ext V₁ V V₂ (i.pull hf eq h₁ hV) (q.pull hf eq hV h₂) (s.pull hf eq h₂ hV)
      (r.pull hf eq hV h₁) i₀ (fun p => hi _) q₀ (fun p => hq _) (fun p => ri _) (fun p => qs _)
      (fun p => sum _) (ih₁ V₁ h₁) (ih₂ V₂ h₂)

variable [Nonempty X] [Nonempty X']

include hf eq in
/-- The weight of a pullback is the pullback of the weight. -/
theorem weight_pull (ex : Exact K') :
    Pulls f (weight (K := K') ρ).form (weight (K := K) (ρ.comp θ)).form := by
  obtain ⟨V₁,h₁⟩ := exists_pulled hf eq ex (plus (K := K') ρ)
  obtain ⟨V₂,h₂⟩ := exists_pulled hf eq ex (minus (K := K') ρ)
  intro p φ sφ φ0 e v
  rw [weight_eq ((plus_good ρ).pull hf eq ex V₁ h₁) ((minus_good ρ).pull hf eq ex V₂ h₂) p
    (centre_mem _),h₁ p φ sφ φ0 e,h₂ p φ sφ φ0 e]; rfl

include hf eq in
/-- Primitives of the weight are compatible with pullback. -/
theorem primitive_pull (ex : Exact K') {β : X' → Ho n n}
    (h : Primitive (weight (K := K') ρ).form β) :
    Primitive (weight (K := K) (ρ.comp θ)).form fun p => β (f p) := by
  have A := affine_pull hf eq h.affine
  refine ⟨A.smooth,fun p x hx => ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨B,-,c⟩ := exists_centre p hx
  obtain ⟨φ,sφ,φ0,e⟩ := hf (K.c p x)
  refine (c _ _ A.d (homAct_one _ _) v).trans ((slope_pull h.smooth sφ φ0 e _).trans ?_)
  rw [c _ _ (weight (K := K) (ρ.comp θ)).form (homAct_one _ _) v,
    weight_pull hf eq ex _ φ sφ φ0 e,h.slope _ 0 (centre_mem _)]
end Pull
end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
