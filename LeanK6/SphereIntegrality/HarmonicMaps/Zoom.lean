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

public import LeanK6.SphereIntegrality.HarmonicMaps.Blow
public import LeanK6.SphereIntegrality.HarmonicMaps.Dilate

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Blowing up a harmonic map

Harmonic maps stay harmonic under a change of the centre and the scale
(`HMap.affine`). The mirror coupling shows that a blow-up keeps the local
Lipschitz constant at the centre (`keep`). -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Filter Topology Metric Set Module Hadamard
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E)

theorem hess_affine {ψ : E → ℝ} (h : ContDiff ℝ ∞ ψ) (c : E) (s : ℝ) (z v : E) :
    hess (fun x => ψ (s • (x-c))) z v v = s^2*hess ψ (s • (z-c)) v v := by
  have a (z : E) : HasFDerivAt (fun x : E => s • (x-c)) (s • (1 : E →L[ℝ] E)) z :=
    ((hasFDerivAt_id z).sub_const c).const_smul s
  have d (z : E) := (h.differentiable (by simp) z).hasFDerivAt
  have d' (z : E) := ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have h₁ : fderiv ℝ (fun x => ψ (s • (x-c))) = fun x => s • fderiv ℝ ψ (s • (x-c)) := funext fun z => by
    refine (((d (s • (z-c))).comp z (a z)).fderiv : fderiv ℝ (ψ ∘ fun x => s • (x-c)) z = _).trans ?_
    ext v
    change fderiv ℝ ψ (s • (z-c)) (s • v) = s*fderiv ℝ ψ (s • (z-c)) v
    rw [map_smul, smul_eq_mul]
  have h₂ := ((d' (s • (z-c))).comp z (a z)).const_smul s
  rw [hess, h₁]
  have : (fun x => s • fderiv ℝ ψ (s • (x-c))) = s • (fderiv ℝ ψ ∘ fun x => s • (x-c)) := rfl
  rw [this, h₂.fderiv]
  change s*fderiv ℝ (fderiv ℝ ψ) (s • (z-c)) (s • v) v = s^2*fderiv ℝ (fderiv ℝ ψ) (s • (z-c)) v v
  rw [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

variable {Y : Type*} [MetricSpace Y] [Hadamard Y] {σ : E → E →L[ℝ] E} {w : E → ℝ} {R : ℝ} {u : E → Y}

/-- The change of the centre and the scale. -/
theorem HMap.affine (h : HMap μ b σ w R u) (c : E) {s R' : ℝ} (s0 : 0 < s) (sub : ∀ z ∈ ball (0 : E) R', c+s • z ∈ ball (0 : E) R) :
    HMap μ b (fun z => σ (c+s • z)) (fun z => w (c+s • z)) R' fun z => u (c+s • z) := by
  refine ⟨?_, fun F hF ψ sm cs t pos => ?_, fun F hF P x hx x' hx' p B ab => ?_⟩
  · obtain ⟨Λ, Λ0, hΛ⟩ := h.lip
    refine ⟨Λ*s, by positivity, fun x x' => (hΛ _ _).trans_eq ?_⟩
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg s0.le, mul_assoc]
  · let ψ' (x : E) : ℝ := ψ (s⁻¹ • (x-c))
    have inv (z : E) : s⁻¹ • (c+s • z-c) = z := by rw [add_sub_cancel_left, inv_smul_smul₀ s0.ne']
    have supp (x : E) (hx : x ∉ (fun z => c+s • z) '' tsupport ψ) : ψ' x = 0 := by
      by_contra ne
      refine hx ⟨s⁻¹ • (x-c), subset_tsupport _ ne, ?_⟩
      simp only [smul_inv_smul₀ s0.ne', add_sub_cancel]
    have K : IsCompact ((fun z => c+s • z) '' tsupport ψ) := cs.isCompact.image (by fun_prop)
    have t' : tsupport ψ' ⊆ ball 0 R := by
      refine (closure_minimal (fun x hx => ?_) K.isClosed).trans (image_subset_iff.mpr fun z hz => sub z (t hz))
      by_contra no
      exact hx (supp x no)
    have := h.sub F hF ψ' (sm.comp (by fun_prop)) (HasCompactSupport.intro K supp) t' fun z => pos _
    rw [← integral_add_left_eq_self _ c] at this
    have t₂ := Measure.integral_comp_smul_of_nonneg μ
      (fun a => F (u (c+a))*((∑ k, hess ψ' (c+a) (σ (c+a) (b k)) (σ (c+a) (b k)))*w (c+a))) s (hR := s0.le)
    have e (z : E) : F (u (c+s • z))*((∑ k, hess ψ' (c+s • z) (σ (c+s • z) (b k)) (σ (c+s • z) (b k)))*w (c+s • z)) =
        (s⁻¹)^2*(F (u (c+s • z))*((∑ k, hess ψ z (σ (c+s • z) (b k)) (σ (c+s • z) (b k)))*w (c+s • z))) := by
      simp only [ψ', hess_affine sm, inv, ← Finset.mul_sum]; ring
    simp only [e] at t₂
    rw [integral_const_mul, smul_eq_mul] at t₂
    refine nonneg_of_mul_nonneg_right (t₂ ▸ mul_nonneg ?_ this) (by positivity)
    exact inv_nonneg.mpr (by positivity)
  · let X : WithLp 2 (E × E) := pr (c+s • x) (c+s • x')
    have ab' : Above (fun z => F (WithLp.toLp 2 (u (one E z), u (two E z)))) X (s⁻¹ • p) (((s⁻¹)^2) • B) := fun ε ε0 => by
      have q : Tendsto (fun z : WithLp 2 (E × E) => s⁻¹ • z) (𝓝 0) (𝓝 0) := by
        have : Continuous fun z : WithLp 2 (E × E) => s⁻¹ • z := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [q.eventually (ab (s^2*ε) (by positivity))] with z hz
      have e₁ : c+s • one E (pr x x'+s⁻¹ • z) = one E (X+z) := by
        simp only [X, map_add, map_smul, one_pr, smul_add, smul_inv_smul₀ s0.ne']; abel
      have e₂ : c+s • two E (pr x x'+s⁻¹ • z) = two E (X+z) := by
        simp only [X, map_add, map_smul, two_pr, smul_add, smul_inv_smul₀ s0.ne']; abel
      simp only [e₁, e₂, one_pr, two_pr] at hz
      simp only [X, one_pr, two_pr, _root_.smul_apply, smul_eq_mul] at hz ⊢
      refine hz.trans_eq ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le]
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      field_simp
    have := h.vis F hF P _ (sub x hx) _ (sub x' hx') _ _ ab'
    simp only [_root_.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)

/-- The distance is a convex Lipschitz function of the pair. -/
theorem test_dist : Test fun p : WithLp 2 (Y × Y) => dist p.fst p.snd := by
  refine ⟨fun p q => mid_dist_mid _ _ _ _, 2, fun p q => ?_⟩
  have h := prod_sq p q
  have h₁ : dist p.fst q.fst ≤ dist p q := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist p.snd q.snd)]) dist_nonneg |>.2
  have h₂ : dist p.snd q.snd ≤ dist p q := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist p.fst q.fst)]) dist_nonneg |>.2
  have t₁ := dist_triangle4 p.fst q.fst q.snd p.snd
  have t₂ := dist_triangle4 q.fst p.fst p.snd q.snd
  rw [dist_comm q.snd p.snd] at t₁
  rw [dist_comm q.fst p.fst] at t₂
  exact abs_le.mpr ⟨by simp only; linarith, by simp only; linarith⟩

/-- A blow-up keeps the local Lipschitz constant at the centre. -/
theorem keep {Λ A : ℝ} (Λ0 : 0 < Λ) (h : HMap μ b σ w R u) (R0 : 0 < R) (A0 : 0 ≤ A)
    (hA : ∀ x ∈ ball (0 : E) R, ∀ x' ∈ ball (0 : E) R, ‖σ x-σ x'‖ ≤ A*‖x-x'‖) (one' : σ 0 = 1)
    (up : ∀ ε > 0, ∃ r > 0, ∀ x ∈ ball (0 : E) r, ∀ x' ∈ ball (0 : E) r, dist (u x) (u x') ≤ (Λ+ε)*‖x-x'‖)
    (low : ∀ ε > 0, ∀ r > 0, ∃ x ∈ ball (0 : E) r, ∃ x' ∈ ball (0 : E) r, (Λ-ε)*‖x-x'‖ < dist (u x) (u x'))
    {r₁ ε₁ : ℝ} (r₁0 : 0 < r₁) (ε₁0 : 0 < ε₁) (ε₁Λ : ε₁ ≤ Λ) :
    ∃ t > 0, t < r₁ ∧ ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → ∃ z e : E, ‖z‖ ≤ r₁ ∧ ‖e‖ = t ∧
      (Λ-ε₁)*(s*t) ≤ dist (u (s • z)) (u (s • (z+e))) := by
  let c : ℝ := 1024*(Fintype.card κ : ℝ)+8
  have c0 : 0 < c := by positivity
  let ρ := r₁/2
  have ρ0 : 0 < ρ := by positivity
  let t := min (1/2) (Real.sqrt (ε₁/(8*c*Λ)))
  have t0 : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have t1 : t ≤ 1/2 := min_le_left _ _
  have t2 : c*(2*Λ)*t^2 ≤ ε₁/4 := by
    have : t^2 ≤ ε₁/(8*c*Λ) := (Real.le_sqrt' t0).mp (min_le_right _ _)
    calc c*(2*Λ)*t^2 ≤ c*(2*Λ)*(ε₁/(8*c*Λ)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε₁/4 := by field_simp; ring
  obtain ⟨r₂, r₂0, up⟩ := up Λ Λ0
  let N : ℝ := Fintype.card κ
  let δ₀ := min (1/2) (Real.sqrt (1/(4*(N*(1+c)+1))))
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have δ₀0 : 0 < δ₀ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  let s₀ := min (min (R/ρ) (r₂/ρ)) (δ₀/((A+1)*ρ))
  refine ⟨ρ*t, by positivity, ?_, s₀, by positivity, fun s s0 hs => ?_⟩
  · simp only [ρ]; nlinarith
  have q0 : 0 < s*ρ := by positivity
  have qR : s*ρ < R := (lt_div_iff₀ ρ0).mp (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have qr : s*ρ < r₂ := (lt_div_iff₀ ρ0).mp (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have qδ : A*(s*ρ) ≤ δ₀ := by
    have := (lt_div_iff₀ (by positivity)).mp (hs.trans_le (min_le_right _ _))
    nlinarith
  by_contra! no
  have inR {r : ℝ} (hr : s*ρ < r) {x : E} (hx : ‖x‖ ≤ 1) : (0 : E)+(s*ρ) • x ∈ ball (0 : E) r := by
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg q0.le]
    exact (mul_le_of_le_one_right q0.le hx).trans_lt hr
  have H := h.affine μ b 0 (R' := 1) q0 fun z hz => inR qR (mem_ball_zero_iff.mp hz).le
  have nd (x x' : E) : ‖(0 : E)+(s*ρ) • x-(0+(s*ρ) • x')‖ = s*ρ*‖x-x'‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg q0.le]
  have key := fun x x' hx hd => mirror b (D := fun x x' => dist (u (0+(s*ρ) • x)) (u (0+(s*ρ) • x')))
    (σ := fun z => σ (0+(s*ρ) • z)) (Λ := 2*Λ*(s*ρ)) (Λ' := (Λ-ε₁)*(s*ρ)) (δ := δ₀) (t := t) (c := c) rfl (by positivity)
    (mul_nonneg (by linarith) q0.le) (by nlinarith) t0 t1 (min_le_left _ _) ?_ ?_ (fun x x' hx hx' => ?_)
    (fun x x' hx hx' hd => ?_) (fun x hx => ?_) (fun x x' hx hx' => ?_) (fun x x' o hx hx' ho => ?_) (x := x) (x' := x') hx hd
  · obtain ⟨x, hx, x', hx', big⟩ := low (ε₁/2) (by positivity) (s*ρ*(t/2)) (by positivity)
    have sc (x : E) : (0 : E)+(s*ρ) • ((s*ρ)⁻¹ • x) = x := by rw [zero_add, smul_inv_smul₀ q0.ne']
    have nx {x : E} (hx : x ∈ ball (0 : E) (s*ρ*(t/2))) : ‖(s*ρ)⁻¹ • x‖ ≤ t/2 := by
      rw [mem_ball_zero_iff] at hx
      rw [norm_smul, norm_inv, Real.norm_of_nonneg q0.le, inv_mul_le_iff₀ q0]
      exact hx.le
    have a := key ((s*ρ)⁻¹ • x) ((s*ρ)⁻¹ • x') ((norm_add_le _ _).trans (by linarith [nx hx, nx hx']))
      ((norm_sub_le _ _).trans (by linarith [nx hx, nx hx']))
    simp only [sc] at a
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg q0.le] at a
    have e : ((Λ-ε₁)*(s*ρ)+c*(2*Λ*(s*ρ))*t^2)*((s*ρ)⁻¹*‖x-x'‖) = (Λ-ε₁+c*(2*Λ)*t^2)*‖x-x'‖ := by field_simp
    rw [e] at a
    have : (Λ-ε₁+c*(2*Λ)*t^2)*‖x-x'‖ ≤ (Λ-ε₁/2)*‖x-x'‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  · have : δ₀^2 ≤ 1/(4*(N*(1+c)+1)) := (Real.le_sqrt' δ₀0).mp (min_le_right _ _)
    calc N*(1+c)*δ₀^2 ≤ N*(1+c)*(1/(4*(N*(1+c)+1))) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1/4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · exact ((H.cont.comp (one E).continuous).dist (H.cont.comp (two E).continuous)).continuousOn
  · refine (up _ (inR qr hx) _ (inR qr hx')).trans_eq ?_
    rw [nd]; ring
  · have a := no (ρ • x) (ρ • (x'-x)) (by
      rw [norm_smul, Real.norm_of_nonneg ρ0.le]; simp only [ρ]; nlinarith) (by
      rw [norm_smul, Real.norm_of_nonneg ρ0.le, norm_sub_rev, hd])
    rw [← smul_add, add_sub_cancel, smul_smul, smul_smul] at a
    simp only [zero_add, hd]
    refine a.le.trans_eq (by ring)
  · have a := hA _ (inR qR hx) 0 (mem_ball_self R0)
    rw [one', sub_zero, zero_add, norm_smul, Real.norm_of_nonneg q0.le] at a
    simp only [zero_add]
    refine a.trans (le_trans ?_ qδ)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right q0.le hx) A0
  · refine (hA _ (inR qR hx) _ (inR qR hx')).trans ?_
    rw [nd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right qδ (norm_nonneg _)
  · have a := H.vis _ test_dist (ℝ ∙ o)ᗮ.reflection x (mem_ball_zero_iff.mpr hx) x' (mem_ball_zero_iff.mpr hx')
    have e (v : E) : (ℝ ∙ o)ᗮ.reflection v = v-(2*⟪o, v⟫) • o := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, ho]
      simp only [RCLike.ofReal_real_eq_id, id, one_pow, div_one, neg_sub]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    simp only [e] at a
    exact a

/-- `Λ` is the Lipschitz constant of the map at the centre. -/
def LocLip (u : E → Y) (Λ : ℝ) : Prop :=
  (∀ ε > 0, ∃ r > 0, ∀ x ∈ ball (0 : E) r, ∀ x' ∈ ball (0 : E) r, dist (u x) (u x') ≤ (Λ+ε)*‖x-x'‖) ∧
    ∀ ε > 0, ∀ r > 0, ∃ x ∈ ball (0 : E) r, ∃ x' ∈ ball (0 : E) r, (Λ-ε)*‖x-x'‖ < dist (u x) (u x')

theorem exists_locLip {u : E → Y} (h : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x x', dist (u x) (u x') ≤ Λ*‖x-x'‖) :
    (∃ Λ > 0, LocLip u Λ) ∨ ∀ ε > 0, ∃ r > 0, ∀ x ∈ ball (0 : E) r, ∀ x' ∈ ball (0 : E) r, dist (u x) (u x') ≤ ε*‖x-x'‖ := by
  let S : Set ℝ := {L | 0 ≤ L ∧ ∃ r > 0, ∀ x ∈ ball (0 : E) r, ∀ x' ∈ ball (0 : E) r, dist (u x) (u x') ≤ L*‖x-x'‖}
  obtain ⟨Λ₁, Λ₁0, hΛ₁⟩ := h
  have ne : S.Nonempty := ⟨Λ₁, Λ₁0, 1, one_pos, fun x _ x' _ => hΛ₁ x x'⟩
  have bd : BddBelow S := ⟨0, fun L hL => hL.1⟩
  have s0 : 0 ≤ sInf S := le_csInf ne fun L hL => hL.1
  have up : ∀ ε > 0, ∃ r > 0, ∀ x ∈ ball (0 : E) r, ∀ x' ∈ ball (0 : E) r, dist (u x) (u x') ≤ (sInf S+ε)*‖x-x'‖ := by
    intro ε ε0
    obtain ⟨L, ⟨-, r, r0, hL⟩, lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) ε0)
    exact ⟨r, r0, fun x hx x' hx' => (hL x hx x' hx').trans (mul_le_mul_of_nonneg_right lt.le (norm_nonneg _))⟩
  rcases s0.eq_or_lt with z | p
  · right
    intro ε ε0
    have := up ε ε0
    rwa [← z, zero_add] at this
  · left
    refine ⟨sInf S, p, up, fun ε ε0 r r0 => ?_⟩
    by_contra! no
    have mem : max (sInf S-ε) 0 ∈ S := ⟨le_max_right _ _, r, r0, fun x hx x' hx' =>
      (no x hx x' hx').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    have := csInf_le bd mem
    rcases le_max_iff.mp this with h | h <;> linarith

/-- The operator is Lipschitz and normalized at the centre. -/
structure Geo (σ : E → E →L[ℝ] E) (w : E → ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  cσ : Continuous σ
  cw : Continuous w
  oneσ : σ 0 = 1
  onew : w 0 = 1
  lip : ∃ A : ℝ, 0 ≤ A ∧ (∀ x ∈ ball (0 : E) R, ∀ x' ∈ ball (0 : E) R, ‖σ x-σ x'‖ ≤ A*‖x-x'‖) ∧
    ∀ x ∈ ball (0 : E) R, ∀ x' ∈ ball (0 : E) R, |w x-w x'| ≤ A*‖x-x'‖
  div : ∀ a : ℝ, WeakSub μ b σ w (ball 0 R) fun _ => a

section Limit
variable {k : Type} [NormedField k] [IsUltrametricDist k] [ProperSpace k] (triv : ∀ a : k, a ≠ 0 → ‖a‖ = 1) {W : Type}
  [AddCommGroup W] [Module k W] {n : ℕ}
include triv

/-- The blow-up of a harmonic map to the norms over a residue field. -/
theorem blow_up (geo : Geo μ b σ w R) {u : E → Bld k W n} (h : HMap μ b σ w R u) {e₀ : Basis (Fin n) k W}
    (centre : u 0 = Bld.pt e₀ 0) {Λ : ℝ} (Λ0 : 0 < Λ) (loc : LocLip u Λ) :
    ∃ (l : Ultrafilter ℕ) (_ : (l : Filter ℕ) ≤ atTop) (v : E → Bld k W n),
      (∀ x, Tendsto (fun q : ℕ × E => Bld.dilate ((q.1 : ℝ)+1) (u (((q.1 : ℝ)+1)⁻¹ • q.2))) (↑l ×ˢ 𝓝 x) (𝓝 (v x))) ∧
        (∀ x x', dist (v x) (v x') ≤ Λ*‖x-x'‖) ∧ (∀ R', HMap μ b (fun _ => 1) (fun _ => 1) R' v) ∧
          ∀ r > 0, ∀ ε > 0, ∃ z e, ‖z-0‖ < r ∧ e ≠ 0 ∧ ‖e‖ < r ∧ (Λ-ε)*‖e‖ ≤ dist (v z) (v (z+e)) := by
  obtain ⟨A, A0, hσ, hw⟩ := geo.lip
  let s (i : ℕ) : ℝ := ((i : ℝ)+1)⁻¹
  have s0 (i) : 0 < s i := by positivity
  have is (i : ℕ) : ((i : ℝ)+1)*s i = 1 := mul_inv_cancel₀ (by positivity)
  have lim : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let v (i : ℕ) (x : E) : Bld k W n := Bld.dilate ((i : ℝ)+1) (u (s i • x))
  have dv (i) (x x' : E) : dist (v i x) (v i x') = ((i : ℝ)+1)*dist (u (s i • x)) (u (s i • x')) :=
    Bld.dilate_dist triv (by positivity) _ _
  have small (M : ℝ) {r : ℝ} (r0 : 0 < r) : ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E) M, s i • x ∈ ball (0 : E) r := by
    filter_upwards [lim.eventually (gt_mem_nhds (by positivity : 0 < r/(|M|+1)))] with i hi x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (s0 i).le]
    rw [lt_div_iff₀ (by positivity)] at hi
    exact (mul_le_mul_of_nonneg_left (hx.le.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (s0 i).le).trans_lt hi
  have H (i) : HMap μ b (fun z => σ (s i • z)) (fun z => w (s i • z)) (R/s i) (v i) := by
    have a := h.affine μ b 0 (R' := R/s i) (s0 i) fun z hz => by
      rw [mem_ball_zero_iff, lt_div_iff₀ (s0 i)] at hz
      rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (s0 i).le, mul_comm]
      exact hz
    simp only [zero_add] at a
    exact a.map μ b (C := univ) (fun _ _ _ _ => trivial) (fun _ => trivial) (Φ := Bld.dilate ((i : ℝ)+1))
      (A := (i : ℝ)+1) (by positivity) (fun x _ y _ => (Bld.dilate_dist triv (by positivity) x y).le)
      fun x _ y _ => Bld.dilate_mid triv (by positivity) x y
  have hR : Tendsto (fun i => R/s i) atTop atTop := by
    have : (fun i => R/s i) = fun i : ℕ => R*((i : ℝ)+1) := funext fun i => by simp only [s, div_inv_eq_mul]
    rw [this]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop geo.pos
  have v0 (i) : v i 0 = Bld.pt e₀ 0 := by
    simp only [v, smul_zero, centre]
    rw [Bld.dilate_pt triv (by positivity)]
    congr 1; funext j; simp
  have near (M : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E) M, A*‖s i • x‖ ≤ ε ∧ s i • x ∈ ball (0 : E) R := by
    filter_upwards [small M (by positivity : 0 < ε/(A+1)), small M geo.pos] with i h₁ h₂ x hx
    refine ⟨?_, h₂ x hx⟩
    have a := (h₁ x hx)
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at a
    nlinarith [norm_nonneg (s i • x)]
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨v', cont, lip', flat⟩ := HMap.limit μ b hl hR H Λ0.le (fun M ε ε0 => by
      obtain ⟨r, r0, hr⟩ := loc.1 ε ε0
      filter_upwards [small M r0] with i hi x hx x' hx'
      rw [dv]
      refine (mul_le_mul_of_nonneg_left (hr _ (hi x hx) _ (hi x' hx')) (by positivity)).trans_eq ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (s0 i).le]
      linear_combination (Λ+ε)*‖x-x'‖*is i)
    (fun i => geo.cσ.comp (continuous_const_smul _)) (fun i => geo.cw.comp (continuous_const_smul _))
    (fun M ε ε0 => by
      filter_upwards [near M ε0] with i hi x hx
      have := hσ _ (hi x hx).2 0 (mem_ball_self geo.pos)
      rw [geo.oneσ, sub_zero] at this
      exact this.trans (hi x hx).1)
    (fun M ε ε0 => by
      filter_upwards [near M ε0] with i hi x hx
      have := hw _ (hi x hx).2 0 (mem_ball_self geo.pos)
      rw [geo.onew, sub_zero] at this
      exact this.trans (hi x hx).1)
    (p := Bld.pt e₀ 0) (A := 0) fun i => by rw [v0, dist_self]
  refine ⟨l, hl, v', cont, lip', flat, fun r r0 ε ε0 => ?_⟩
  obtain ⟨t, t0, tr, s₁, s₁0, hs⟩ := keep μ b Λ0 h geo.pos A0 hσ geo.oneσ loc.1 loc.2 (r₁ := r/2) (ε₁ := min ε Λ)
    (by positivity) (lt_min ε0 Λ0) (min_le_right _ _)
  have ev : ∀ᶠ i in (l : Filter ℕ), ∃ z e : E, ‖z‖ ≤ r/2 ∧ ‖e‖ = t ∧ (Λ-min ε Λ)*t ≤ dist (v i z) (v i (z+e)) := by
    refine Filter.Eventually.filter_mono hl ?_
    filter_upwards [lim.eventually (gt_mem_nhds s₁0)] with i hi
    obtain ⟨z, e, hz, he, big⟩ := hs (s i) (s0 i) hi
    refine ⟨z, e, hz, he, ?_⟩
    rw [dv]
    have := mul_le_mul_of_nonneg_left big (by positivity : (0 : ℝ) ≤ (i : ℝ)+1)
    refine le_trans (le_of_eq ?_) this
    linear_combination -(Λ-min ε Λ)*t*is i
  obtain ⟨z, hz⟩ := ev.choice
  obtain ⟨e, he⟩ := hz.choice
  -- the limits of the pairs
  obtain ⟨z', hz', tz⟩ := (isCompact_closedBall (0 : E) (r/2)).ultrafilter_le_nhds (l.map z)
    (le_principal_iff.mpr (he.mono fun i hi => mem_closedBall_zero_iff.mpr hi.1))
  obtain ⟨e', he', te⟩ := (isCompact_sphere (0 : E) t).ultrafilter_le_nhds (l.map e)
    (le_principal_iff.mpr (he.mono fun i hi => mem_sphere_zero_iff_norm.mpr hi.2.1))
  have tz : Tendsto z l (𝓝 z') := tz
  have te : Tendsto e l (𝓝 e') := te
  have ne' : ‖e'‖ = t := mem_sphere_zero_iff_norm.mp he'
  refine ⟨z', e', ?_, norm_pos_iff.mp (by rw [ne']; exact t0), by rw [ne']; linarith, ?_⟩
  · rw [sub_zero]; linarith [mem_closedBall_zero_iff.mp hz']
  · have a₁ := (cont z').comp (tendsto_id.prodMk tz)
    have a₂ := (cont (z'+e')).comp (tendsto_id.prodMk (tz.add te))
    have a₃ := a₁.dist a₂
    have a₄ := ge_of_tendsto a₃ (he.mono fun i hi => hi.2.2)
    rw [ne']
    exact (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε Λ]) t0.le).trans a₄
end Limit

end HarmonicMaps
