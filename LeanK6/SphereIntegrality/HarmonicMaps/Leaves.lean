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

public import LeanK6.SphereIntegrality.HarmonicMaps.Leaf
public import LeanK6.SphereIntegrality.HarmonicMaps.CommonBound

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The cutoff energy near a point

Near a point the cutoff energy and the cutoff current of the sheets of any
nearby point are given by the sheets of the point (`near_same`). -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : ℕ}

theorem Sheets.wt_mul {D : Sheets E} {l : Fin D.k} (h : 0 < D.m l) (x : E) : (D.m l : ℝ)•D.wt l x = fderiv ℝ (D.Q l) x := by
  rw [Sheets.wt,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne'),one_smul]
theorem Sheets.two_mul' {D : Sheets E} {l : Fin D.k} (h : 0 < D.m l) (x : E) : (D.m l : ℝ)•D.two x l = levi (D.Q l) x := by
  rw [Sheets.two,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne'),one_smul]

/-- The refinement of the sheets `D` at `y` by the sheets `D'` at `x`. -/
def Finer (D : Sheets E) (x : E) (D' : Sheets E) (ε : ℝ) : Prop := ∃ g : Fin D'.k → Fin D.k,
  (∀ l, D.m l = ∑ l' ∈ univ.filter fun l' => g l' = l, D'.m l') ∧
  (∀ᶠ z in 𝓝 x, ∀ l, fderiv ℝ (D.Q l) z = ∑ l' ∈ univ.filter fun l' => g l' = l, fderiv ℝ (D'.Q l') z) ∧
    ∀ l', ‖D'.wt l' x-D.wt (g l') x‖ ≤ ε

/-- The second derivatives of the sheets add up. -/
theorem levi_sum {D D' : Sheets E} {x : E} (s : ∀ l', ContDiffAt ℝ ∞ (D'.Q l') x) {g : Fin D'.k → Fin D.k}
    (h : ∀ᶠ z in 𝓝 x, ∀ l, fderiv ℝ (D.Q l) z = ∑ l' ∈ univ.filter fun l' => g l' = l, fderiv ℝ (D'.Q l') z) (l : Fin D.k) :
    levi (D.Q l) x = ∑ l' ∈ univ.filter fun l' => g l' = l, levi (D'.Q l') x := by
  have e : hess (D.Q l) x = ∑ l' ∈ univ.filter fun l' => g l' = l, hess (D'.Q l') x := by
    rw [hess,(show fderiv ℝ (D.Q l) =ᶠ[𝓝 x] _ from h.mono fun z hz => hz l).fderiv_eq]
    exact (HasFDerivAt.fun_sum fun l' _ => hess_deriv ((s l').of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).fderiv
  ext v w
  rw [levi_apply,e]
  simp only [_root_.sum_apply,levi_apply,sum_add_distrib]

theorem near_same {D₀ : Sheets E} {y₀ : E} {b : E → E →L[ℝ] E} (cb : ContinuousAt b y₀) (symm : ∀ v w, ⟪b y₀ v,w⟫ = ⟪v,b y₀ w⟫)
    (pos : ∀ v, 0 ≤ ⟪b y₀ v,v⟫) (s₀ : ∀ l, ContDiffAt ℝ ∞ (D₀.Q l) y₀) (p₀ : ∀ l, 0 < D₀.m l) {P : E → Sheets E → Prop}
    (sP : ∀ᶠ x in 𝓝 y₀, ∀ D', P x D' → ∀ l, ContDiffAt ℝ ∞ (D'.Q l) x) (pP : ∀ᶠ x in 𝓝 y₀, ∀ D', P x D' → ∀ l, 0 < D'.m l)
    (ref : ∀ ε > 0, ∀ᶠ x in 𝓝 y₀, ∀ D', P x D' → Finer D₀ x D' ε) (δ : ℝ) :
    ∀ᶠ x in 𝓝 y₀, ∀ D', P x D' → ∀ (f' : Fin N → Fin D'.k) (f : Fin N → Fin D₀.k), Lab D'.m f' → Lab D₀.m f →
      D'.enr f' δ (b x) x = D₀.enr f δ (b x) x ∧ D'.cur f' δ (b x) x = D₀.cur f δ (b x) x := by
  classical
  obtain ⟨ξ,hξ⟩ := exists_frame symm pos
  let s : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ E) → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi fun k => (innerSL ℝ (ξ k)).toLinearMap
  have hs : ∀ v w, ⟪s v,s w⟫ = ⟪b y₀ v,w⟫ := fun v w => by
    rw [← hξ v,sum_inner,PiLp.inner_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left]
    change ⟪ξ k,w⟫*⟪ξ k,v⟫ = _
    ring
  let Ψ (q : (Fin N → E) × (E →L[ℝ] E)) : Fin N → Fin N → ℝ := (δ^2)⁻¹•gram (fun i => q.2 (q.1 i)) q.1
  have cΨ : Continuous Ψ := by
    have a : Continuous fun q : (Fin N → E) × (E →L[ℝ] E) => gram (fun i => q.2 (q.1 i)) q.1 :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_snd.clm_apply ((continuous_apply i).comp continuous_fst)).inner ((continuous_apply j).comp continuous_fst)
    exact a.const_smul ((δ^2)⁻¹ : ℝ)
  have loc : ∀ σ : Fin N → Fin D₀.k, ∃ U : Set (Fin N → Fin N → ℝ), IsOpen U ∧ (∀ G ∈ U, ∀ G' ∈ U,
      (∀ f : Fin N → Fin N, (∀ i j, repr σ i = repr σ j → f i = f j) → Coincide.part f G = Coincide.part f G') → gr G = gr G') ∧
        ∃ ρ > 0, ∀ c B, ‖c-D₀.low σ y₀‖ < ρ → ‖B-b y₀‖ < ρ → Ψ (c,B) ∈ U := by
    intro σ
    obtain ⟨U,oU,mU,h⟩ := gr_near (c₀ := fun i => δ⁻¹•s (D₀.low σ y₀ i)) (g := repr σ) fun i j e => by
      rw [Sheets.low,Sheets.low,(repr_eq σ i j).mp e]
    refine ⟨U,oU,h,?_⟩
    have e : Ψ (D₀.low σ y₀,b y₀) = gram (fun i => δ⁻¹•s (D₀.low σ y₀ i)) (fun i => δ⁻¹•s (D₀.low σ y₀ i)) := by
      funext i j
      change (δ^2)⁻¹*⟪b y₀ _,_⟫ = ⟪_,_⟫
      rw [real_inner_smul_left,real_inner_smul_right,hs]; ring
    rw [← e] at mU
    obtain ⟨ρ,ρ0,hρ⟩ := Metric.mem_nhds_iff.mp (cΨ.continuousAt.preimage_mem_nhds (oU.mem_nhds mU))
    exact ⟨ρ,ρ0,fun c B h₁ h₂ => hρ (by rw [mem_ball,Prod.dist_eq,dist_eq_norm,dist_eq_norm]; exact max_lt h₁ h₂)⟩
  choose U oU hU ρ ρ0 hρ using loc
  obtain ⟨r,r0,hr⟩ := common_bound ρ0
  let S := ‖sharp E‖+1
  have S0 : 0 < S := by positivity
  have wc : ∀ σ : Fin N → Fin D₀.k, ∀ᶠ x in 𝓝 y₀, ‖D₀.low σ x-D₀.low σ y₀‖ < r/2 := fun σ => by
    have : ContinuousAt (D₀.low σ) y₀ := continuousAt_pi.mpr fun i => by
      have c : ContinuousAt (fderiv ℝ (D₀.Q (σ i))) y₀ := ((s₀ (σ i)).fderiv_right (m := 0) (by simp)).continuousAt
      exact (sharp E).continuous.continuousAt.comp (c.const_smul (D₀.m (σ i) : ℝ)⁻¹)
    filter_upwards [Metric.tendsto_nhds.mp this (r/2) (half_pos r0)] with x hx
    rwa [dist_eq_norm] at hx
  filter_upwards [eventually_all.mpr wc,Metric.tendsto_nhds.mp cb r r0,ref (r/(4*S)) (by positivity),sP,pP] with x h₁ h₂ h₃ h₄ h₅
    D' hD f' f Lf' Lf
  rw [dist_eq_norm] at h₂
  obtain ⟨g,gm,gQ,gw⟩ := h₃ D' hD
  let σ := fun i => g (f' i)
  have a₁ := avg_lab (V := E) Lf' p₀ gm (φ := fun l => sharp E (D₀.wt l x)) (φ' := fun l => sharp E (D'.wt l x)) fun l => by
    simp only [← map_smul,← map_sum]
    rw [Sheets.wt_mul (p₀ l),gQ.self_of_nhds l]
    exact congrArg _ (sum_congr rfl fun l' _ => (Sheets.wt_mul (h₅ D' hD l') x).symm)
  have a₂ : ∀ v, avg (repr σ) (fun i => sharp E (D'.two x (f' i) v)) = fun i => sharp E (D₀.two x (σ i) v) := fun v =>
    (avg_lab (V := E) Lf' p₀ gm (φ := fun l => sharp E (D₀.two x l v)) (φ' := fun l => sharp E (D'.two x l v)) fun l => by
      simp only [← map_smul (sharp E),← map_sum]
      have t : ∀ {D : Sheets E} {l : Fin D.k}, 0 < D.m l → (D.m l : ℝ)•D.two x l v = levi (D.Q l) x v := fun {D l} h => by
        rw [← Sheets.two_mul' h]; rfl
      rw [t (p₀ l),levi_sum (h₄ D' hD) gQ l,_root_.sum_apply]
      exact congrArg _ (sum_congr rfl fun l' _ => (t (h₅ D' hD l')).symm)).2
  have Lσ : Lab D₀.m σ := a₁.1
  have a₁' : avg (repr σ) (D'.low f' x) = D₀.low σ x := a₁.2
  have a₃ : avg (repr σ) (fun i => b x (D'.low f' x i)) = fun i => b x (D₀.low σ x i) := by
    have := avg_map (repr σ) (b x).toLinearMap (D'.low f' x)
    refine this.trans ?_
    rw [a₁']; rfl
  have m₀ : (δ^2)⁻¹•D₀.mat σ (b x) x ∈ U σ := hρ σ _ _ ((h₁ σ).trans (by linarith [hr σ])) (h₂.trans_le (hr σ))
  have m' : (δ^2)⁻¹•D'.mat f' (b x) x ∈ U σ := by
    refine hρ σ (D'.low f' x) (b x) ?_ (h₂.trans_le (hr σ))
    have c : ‖D'.low f' x-D₀.low σ x‖ ≤ r/4 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      change ‖sharp E _-sharp E _‖ ≤ _
      rw [← map_sub]
      refine ((sharp E).le_opNorm _).trans ((mul_le_mul (by simp only [S]; linarith : ‖sharp E‖ ≤ S) (gw (f' i)) (norm_nonneg _) S0.le).trans_eq ?_)
      field_simp
    have := norm_add_le (D'.low f' x-D₀.low σ x) (D₀.low σ x-D₀.low σ y₀)
    rw [sub_add_sub_cancel] at this
    linarith [h₁ σ,hr σ]
  have e : ∀ q : Fin N → Fin N, (∀ i j, repr σ i = repr σ j → q i = q j) →
      Coincide.part q ((δ^2)⁻¹•D'.mat f' (b x) x) = Coincide.part q ((δ^2)⁻¹•D₀.mat σ (b x) x) := fun q hq => by
    rw [map_smul,map_smul,Sheets.mat,Sheets.mat,← part_avg hq,a₁',a₃]
  have pm := D₀.enr_perm (δ := δ) (b := b x) (y := x) Lσ Lf
  rw [← pm.1,← pm.2]
  constructor
  · rw [Sheets.enr,Sheets.enr,hU σ _ m' _ m₀ e]
  · ext v
    change fderiv ℝ gr _ (D'.arg f' (b x) x v) = fderiv ℝ gr _ (D₀.arg σ (b x) x v)
    refine gr_near_deriv (oU σ) (hU σ) m' m₀ e fun q hq => ?_
    rw [Sheets.arg_gram,Sheets.arg_gram,← part_avg hq,a₃,a₂]
end HarmonicMaps
