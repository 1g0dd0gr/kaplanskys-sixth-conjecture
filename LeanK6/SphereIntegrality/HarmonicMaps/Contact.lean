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

public import LeanK6.SphereIntegrality.HarmonicMaps.Lead

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The inequality at the points of contact, in the limit -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The steps of small width in a ball. -/
structure Swift (F : Filter ℝ) (R r : ℝ) (τ : E → E →L[ℝ] E) (q : ℝ → E → E → ℝ) (C : ℝ) : Prop where
  ne : F.NeBot
  le : F ≤ 𝓝[>] 0
  hR : 29 ≤ R
  C0 : 0 ≤ C
  cτ : ContinuousOn τ (ball 0 r)
  nτ : ∀ y ∈ ball (0 : E) r, ‖τ y‖ ≤ 2
  dens : ∀ᶠ h in F, ∀ y ∈ ball (0 : E) r, Dens R (q h y)
  near : ∀ᶠ h in F, ∀ y ∈ ball (0 : E) r, ∀ ζ, |q h y ζ-bell (‖ζ‖^2)/(∫ ζ : E, bell (‖ζ‖^2))| ≤ C*h
  mean : ∀ ε, 0 < ε → ∀ᶠ h in F, ∀ y ∈ ball (0 : E) r, ∀ L : E →L[ℝ] ℝ, |∫ ζ, q h y ζ*L ζ| ≤ ε*h*‖L‖

/-- The inner product of the pairs. -/
def prI (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (one E) (one E)+(innerSL ℝ).bilinearComp (two E) (two E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prI_apply (v : WithLp 2 (E × E)) : prI E v v = ‖v‖^2 := by
  rw [pr_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lin_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : V →L[ℝ] ℝ) : ∃ N, 0 ≤ N ∧ ∀ v, |l v| ≤ N*‖v‖ :=
  ⟨|‖l‖|, abs_nonneg _, fun v => (l.le_opNorm v).trans (by gcongr; exact le_abs_self _)⟩

/-- The linear part of a coupled step. -/
theorem Swift.lin {R : ℝ} {q q' : E → ℝ} (d₁ : Dens R q) (d₂ : Dens R q') {ε : ℝ} (ε0 : 0 ≤ ε)
    (h₁ : ∀ L : E →L[ℝ] ℝ, |∫ ζ, q ζ*L ζ| ≤ ε*‖L‖) (h₂ : ∀ L : E →L[ℝ] ℝ, |∫ ζ, q' ζ*L ζ| ≤ ε*‖L‖)
    {S₁ S₂ : E →L[ℝ] E} (n₁ : ‖S₁‖ ≤ 2) (n₂ : ‖S₂‖ ≤ 2) {π : Measure (E × E)} [IsProbabilityMeasure π] (m₁ : π.map Prod.fst = dense q) (m₂ : π.map Prod.snd = dense q')
    (l : WithLp 2 (E × E) →L[ℝ] ℝ) {N : ℝ} (N0 : 0 ≤ N) (hl : ∀ v, |l v| ≤ N*‖v‖) :
    ∫ x, l (pr (S₁ x.1) (S₂ x.2)) ∂π ≤ 4*N*ε := by
  let L₁ := l.comp (prL S₁ 0)
  let L₂ := l.comp (prL 0 S₂)
  have b₁ : ‖L₁‖ ≤ 2*N := L₁.opNorm_le_bound (by positivity) fun ζ => by
    have a := hl (pr (S₁ ζ) 0)
    have b := pr_norm (S₁ ζ) (0 : E)
    have c := S₁.le_of_opNorm_le n₁ ζ
    rw [norm_zero, add_zero] at b
    calc ‖L₁ ζ‖ = |l (pr (S₁ ζ) 0)| := rfl
      _ ≤ N*(2*‖ζ‖) := a.trans (by gcongr; exact b.trans c)
      _ = _ := by ring
  have b₂ : ‖L₂‖ ≤ 2*N := L₂.opNorm_le_bound (by positivity) fun ζ => by
    have a := hl (pr 0 (S₂ ζ))
    have b := pr_norm (0 : E) (S₂ ζ)
    have c := S₂.le_of_opNorm_le n₂ ζ
    rw [norm_zero, zero_add] at b
    calc ‖L₂ ζ‖ = |l (pr 0 (S₂ ζ))| := rfl
      _ ≤ N*(2*‖ζ‖) := a.trans (by gcongr; exact b.trans c)
      _ = _ := by ring
  have s₁ := d₁.supp
  have s₂ := d₂.supp
  rw [← m₁] at s₁
  rw [← m₂] at s₂
  have i₁ : Integrable (fun x : E × E => L₁ x.1) π := Integrable.of_bound (L₁.continuous.comp continuous_fst).aestronglyMeasurable (‖L₁‖*R)
    ((ae_of_ae_map measurable_fst.aemeasurable s₁).mono fun x hx => (L₁.le_opNorm _).trans (by gcongr))
  have i₂ : Integrable (fun x : E × E => L₂ x.2) π := Integrable.of_bound (L₂.continuous.comp continuous_snd).aestronglyMeasurable (‖L₂‖*R)
    ((ae_of_ae_map measurable_snd.aemeasurable s₂).mono fun x hx => (L₂.le_opNorm _).trans (by gcongr))
  have e : ∫ x, l (pr (S₁ x.1) (S₂ x.2)) ∂π = (∫ ζ, q ζ*L₁ ζ)+∫ ζ, q' ζ*L₂ ζ := by
    rw [← dense_int d₁.meas.measurable d₁.nonneg, ← dense_int d₂.meas.measurable d₂.nonneg, ← m₁, ← m₂,
      integral_map measurable_fst.aemeasurable L₁.continuous.aestronglyMeasurable, integral_map measurable_snd.aemeasurable L₂.continuous.aestronglyMeasurable,
      ← integral_add i₁ i₂]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ = l (pr (S₁ x.1) 0)+l (pr 0 (S₂ x.2))
    rw [← map_add]
    refine congrArg l ?_
    change pr (S₁ x.1) (S₂ x.2) = pr (S₁ x.1+0) (0+S₂ x.2)
    rw [add_zero, zero_add]
  rw [e]
  have a₁ := (abs_le.mp ((h₁ L₁).trans (mul_le_mul_of_nonneg_left b₁ ε0))).2
  have a₂ := (abs_le.mp ((h₂ L₂).trans (mul_le_mul_of_nonneg_left b₂ ε0))).2
  linarith

set_option maxHeartbeats 1000000 in
/-- The limit of the maps satisfies the inequality in the sense of viscosity. -/
theorem contact {m : ℝ} (m0 : 0 < m) (hm : ∀ a c : E, ∫ ζ : E, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {F : Filter ℝ} {R r C : ℝ} {τ : E → E →L[ℝ] E} {q : ℝ → E → E → ℝ} (S : Swift F R r τ q C)
    {φ : ℝ → E → E → ℝ} {f : E → E → ℝ} (cφ : ∀ᶠ h in F, Continuous fun x : E × E => φ h x.1 x.2)
    (lim : ∀ η, 0 < η → ∀ᶠ h in F, ∀ y ∈ ball (0 : E) r, ∀ y' ∈ ball (0 : E) r, |φ h y y'-f y y'| ≤ η) {C₃ : ℝ} (C₃0 : 0 ≤ C₃)
    (st : ∀ᶠ h in F, ∀ y ∈ ball (0 : E) r, ∀ y' ∈ ball (0 : E) r, ∀ π : Measure (E × E), IsProbabilityMeasure π → π.map Prod.fst = dense (q h y) →
      π.map Prod.snd = dense (q h y') → φ h y y' ≤ ∫ x, φ h (y+h • τ y x.1) (y'+h • τ y' x.2) ∂π+C₃*h^3)
    (P : E ≃ₗᵢ[ℝ] E) {x x' : E} (hx : x ∈ ball (0 : E) r) (hx' : x' ∈ ball (0 : E) r) :
    Vis (fun k => pr (τ x (b k)) (τ x' (P (b k)))) (fun z => f (one E z) (two E z)) (pr x x') := by
  intro p B ab
  have R0 : 0 < R := by linarith [S.hR]
  have _ := S.ne
  set ξ := fun k => pr (τ x (b k)) (τ x' (P (b k)))
  -- a strict form
  suffices H : ∀ ε : ℝ, 0 < ε → 0 ≤ ∑ k, (B+(2*ε) • prI E) (ξ k) (ξ k) by
    refine ge_of_tendsto' (f := fun n : ℕ => (∑ k, B (ξ k) (ξ k))+2*(1/((n : ℝ)+1))*∑ k, ‖ξ k‖^2) (x := atTop) ?_ fun n => ?_
    · have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).mul_const (∑ k, ‖ξ k‖^2) |>.const_add (∑ k, B (ξ k) (ξ k))
      simpa only [mul_zero, zero_mul, add_zero] using this
    · refine (H (1/((n : ℝ)+1)) (by positivity)).trans_eq ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← prI_apply]; rfl
  intro ε ε0
  set B' := B+(2*ε) • prI E with hB'
  have eB' (v : WithLp 2 (E × E)) : B' v v = B v v+2*ε*‖v‖^2 := by rw [← prI_apply]; rfl
  let X := pr x x'
  let T (z : WithLp 2 (E × E)) : ℝ := ∑ k, B' (pr (τ (one E (X+z)) (b k)) (τ (two E (X+z)) (P (b k)))) (pr (τ (one E (X+z)) (b k)) (τ (two E (X+z)) (P (b k))))
  have T0 : T 0 = ∑ k, B' (ξ k) (ξ k) := by simp only [T, add_zero]; rfl
  have in₁ : ∀ᶠ z in 𝓝 (0 : WithLp 2 (E × E)), one E (X+z) ∈ ball (0 : E) r := by
    have c : Continuous fun z => one E (X+z) := (one E).continuous.comp (by fun_prop)
    exact c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [add_zero]; exact hx))
  have in₂ : ∀ᶠ z in 𝓝 (0 : WithLp 2 (E × E)), two E (X+z) ∈ ball (0 : E) r := by
    have c : Continuous fun z => two E (X+z) := (two E).continuous.comp (by fun_prop)
    exact c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [add_zero]; exact hx'))
  have cT : ContinuousAt T 0 := by
    have c₁ : ContinuousAt (fun z => τ (one E (X+z))) 0 := by
      have c : Continuous fun z => one E (X+z) := (one E).continuous.comp (by fun_prop)
      exact ContinuousAt.comp (g := τ) (S.cτ.continuousAt (isOpen_ball.mem_nhds (by rw [add_zero]; exact hx))) c.continuousAt
    have c₂ : ContinuousAt (fun z => τ (two E (X+z))) 0 := by
      have c : Continuous fun z => two E (X+z) := (two E).continuous.comp (by fun_prop)
      exact ContinuousAt.comp (g := τ) (S.cτ.continuousAt (isOpen_ball.mem_nhds (by rw [add_zero]; exact hx'))) c.continuousAt
    refine tendsto_finsetSum _ fun k _ => ?_
    have c₃ : ContinuousAt (fun z => pr (τ (one E (X+z)) (b k)) (τ (two E (X+z)) (P (b k)))) 0 :=
      (WithLp.prod_continuous_toLp 2 E E).continuousAt.comp ((c₁.clm_apply continuousAt_const).prodMk (c₂.clm_apply continuousAt_const))
    exact (B'.continuous.continuousAt.comp c₃).clm_apply c₃
  obtain ⟨N, N0, hN⟩ := bil_bound B'
  obtain ⟨Np, Np0, hNp⟩ := lin_bound p
  have M0 := bell_mass E
  set m₀ := ∫ ζ : E, bell (‖ζ‖^2) with hm₀
  let v := volume.real (closedBall (0 : E) R)
  let N₁ := Np+2*N
  let C₄ := 2*(C*(4*R)^2*v)*N+C₃
  have C₄0 : 0 ≤ C₄ := by have := S.C0; positivity
  -- the inequality up to an error
  have key (ε₁ : ℝ) (ε₁0 : 0 < ε₁) : 0 ≤ 4*N₁*ε₁+m₀⁻¹*(m*(T 0+ε₁))+C₄*ε₁ := by
    obtain ⟨δ₁, δ₁0, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp ((ab ε ε0).and (in₁.and in₂))
    obtain ⟨δ₂, δ₂0, hδ₂⟩ := Metric.continuousAt_iff.mp cT ε₁ ε₁0
    let δ := min (δ₁/2) 1
    have δ0 : 0 < δ := lt_min (by positivity) one_pos
    have hδ {z : WithLp 2 (E × E)} (hz : ‖z‖ ≤ δ) := hδ₁ z (mem_ball_zero_iff.mpr (by linarith [min_le_left (δ₁/2) 1]))
    let η := min (δ/2) (δ₂/2)
    have η0 : 0 < η := lt_min (by positivity) (by positivity)
    have hs : ∀ᶠ h in F, 0 < h ∧ h < min ε₁ (δ/(8*R)) := S.le (Ioo_mem_nhdsGT (lt_min ε₁0 (by positivity)))
    obtain ⟨h, ⟨h0, hh⟩, hc, hl, hst, hd, hn, hme⟩ :=
      (hs.and (cφ.and ((lim (ε*η^2/4) (by positivity)).and (st.and (S.dens.and (S.near.and (S.mean ε₁ ε₁0))))))).exists
    have hh₁ := hh.trans_le (min_le_left _ _)
    have hh₂ : h*(4*R) ≤ δ/2 := by
      have := (lt_div_iff₀ (by positivity)).mp (hh.trans_le (min_le_right _ _)); linarith
    let g (z : WithLp 2 (E × E)) : ℝ := p z+B' z z
    let Φ (z : WithLp 2 (E × E)) : ℝ := φ h (one E (X+z)) (two E (X+z))-g z
    have cg : Continuous g := p.continuous.add (B'.continuous.clm_apply continuous_id)
    have cΦ : Continuous Φ := by
      have c₁ : Continuous fun z => one E (X+z) := (one E).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z => two E (X+z) := (two E).continuous.comp (by fun_prop)
      exact (hc.comp (c₁.prodMk c₂)).sub cg
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨z, hz, mz⟩ := (isCompact_closedBall (0 : WithLp 2 (E × E)) δ).exists_isMaxOn ⟨0, mem_closedBall_self δ0.le⟩ cΦ.continuousOn
    rw [mem_closedBall_zero_iff] at hz
    -- the maximum is near the centre
    have zη : ‖z‖ ≤ η := by
      have a₁ : Φ 0 ≤ Φ z := mz (mem_closedBall_self δ0.le)
      have a₂ := abs_le.mp (hl _ (hδ (z := 0) (by simpa using δ0.le)).2.1 _ (hδ (z := 0) (by simpa using δ0.le)).2.2)
      have a₃ := abs_le.mp (hl _ (hδ hz).2.1 _ (hδ hz).2.2)
      have a₄ : f (one E (X+z)) (two E (X+z)) ≤ f (one E X) (two E X)+p z+B z z+ε*‖z‖^2 := (hδ hz).1
      have a₅ : g 0 = 0 := by simp only [g, map_zero, add_zero]
      have a₇ : g z = p z+(B z z+2*ε*‖z‖^2) := by simp only [g, eB']
      simp only [Φ, a₅, sub_zero, a₇] at a₁
      rw [add_zero] at a₁ a₂
      have a₆ : ε*‖z‖^2 ≤ ε*η^2 := by linarith [a₂.1, a₃.2]
      exact abs_le_of_sq_le_sq' (le_of_mul_le_mul_left a₆ ε0) η0.le |>.2
    have zδ : ‖z‖ ≤ δ/2 := zη.trans (min_le_left _ _)
    set y := one E (X+z)
    set y' := two E (X+z)
    have hy := (hδ hz).2.1
    have hy' := (hδ hz).2.2
    have n₁ := S.nτ y hy
    have n₂ := S.nτ y' hy'
    have d₁ := hd y hy
    have d₂ := hd y' hy'
    obtain ⟨π, pπ, m₁, m₂, sup, qu⟩ := couple_two hm b S.hR (mul_nonneg S.C0 h0.le) d₁ d₂ (hn y hy) (hn y' hy') n₁ n₂ P
    let V (x : E × E) : WithLp 2 (E × E) := pr (τ y x.1) (τ y' x.2)
    have cV : Continuous V := (WithLp.prod_continuous_toLp 2 E E).comp (((τ y).continuous.comp continuous_fst).prodMk ((τ y').continuous.comp continuous_snd))
    have nV : ∀ᵐ x ∂π, ‖V x‖ ≤ 4*R := sup.mono fun x hx => by
      have a₁ := (τ y).le_of_opNorm_le n₁ x.1
      have a₂ := (τ y').le_of_opNorm_le n₂ x.2
      have := pr_norm (τ y x.1) (τ y' x.2)
      simp only [V]
      linarith [hx.1, hx.2]
    let l : WithLp 2 (E × E) →L[ℝ] ℝ := p+B' z+B'.flip z
    have hl₁ (w : WithLp 2 (E × E)) : |l w| ≤ N₁*‖w‖ := by
      have z1 : ‖z‖ ≤ 1 := hz.trans (min_le_right _ _)
      have a₁ := hNp w
      have a₂ := hN z w
      have a₃ := hN w z
      have a₄ : N*‖z‖*‖w‖ ≤ N*‖w‖ := by nlinarith [mul_nonneg N0 (norm_nonneg w)]
      calc |l w| = |p w+B' z w+B' w z| := rfl
        _ ≤ |p w|+|B' z w|+|B' w z| := abs_add_three _ _ _
        _ ≤ Np*‖w‖+N*‖w‖+N*‖w‖ := by
            have : N*‖w‖*‖z‖ = N*‖z‖*‖w‖ := by ring
            linarith
        _ = _ := by simp only [N₁]; ring
    have exp (w : WithLp 2 (E × E)) : g (z+h • w)-g z = h*l w+h^2*B' w w := by
      have e₁ : B' (z+h • w) (z+h • w) = B' z z+h*B' z w+h*B' w z+h^2*B' w w := by
        have t (a : WithLp 2 (E × E)) : B' (z+h • w) a = B' z a+h*B' w a := by
          change B'.flip a _ = _
          rw [map_add, map_smul]; rfl
        rw [t, map_add, map_smul, map_add, map_smul]
        simp only [smul_eq_mul]; ring
      change p (z+h • w)+_-(p z+_) = h*(p w+B' z w+B' w z)+_
      rw [e₁, map_add, map_smul, smul_eq_mul]; ring
    have ib {u : WithLp 2 (E × E) → ℝ} (cu : Continuous u) : Integrable (fun x => u (V x)) π := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : WithLp 2 (E × E)) (4*R)).exists_bound_of_continuousOn cu.continuousOn
      exact Integrable.of_bound (cu.comp cV).aestronglyMeasurable M (nV.mono fun x hx => hM _ (mem_closedBall_zero_iff.mpr hx))
    have pt : ∀ᵐ x ∂π, φ h (y+h • τ y x.1) (y'+h • τ y' x.2) ≤ φ h y y'+(h*l (V x)+h^2*B' (V x) (V x)) := nV.mono fun x hx => by
      have a : ‖z+h • V x‖ ≤ δ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg h0.le]
        have := mul_le_mul_of_nonneg_left hx h0.le
        linarith
      have c : Φ (z+h • V x) ≤ Φ z := mz (mem_closedBall_zero_iff.mpr a)
      have e₁ : one E (X+(z+h • V x)) = y+h • τ y x.1 := by rw [← add_assoc, map_add, map_smul]; rfl
      have e₂ : two E (X+(z+h • V x)) = y'+h • τ y' x.2 := by rw [← add_assoc, map_add, map_smul]; rfl
      simp only [Φ, e₁, e₂] at c
      have := exp (V x)
      linarith
    have il : Integrable (fun x => l (V x)) π := ib l.continuous
    have iB : Integrable (fun x => B' (V x) (V x)) π := ib (u := fun w => B' w w) (B'.continuous.clm_apply continuous_id)
    have iφ : Integrable (fun x : E × E => φ h (y+h • τ y x.1) (y'+h • τ y' x.2)) π := by
      have c₁ : Continuous fun w => φ h (one E (X+(z+h • w))) (two E (X+(z+h • w))) :=
        hc.comp (((one E).continuous.comp (by fun_prop : Continuous fun w => X+(z+h • w))).prodMk ((two E).continuous.comp (by fun_prop : Continuous fun w => X+(z+h • w))))
      refine (ib c₁).congr (.of_forall fun x => ?_)
      have e₁ : one E (X+(z+h • V x)) = y+h • τ y x.1 := by rw [← add_assoc, map_add, map_smul]; rfl
      have e₂ : two E (X+(z+h • V x)) = y'+h • τ y' x.2 := by rw [← add_assoc, map_add, map_smul]; rfl
      simp only [e₁, e₂]
    have I := integral_mono_ae iφ ((integrable_const _).add ((il.const_mul h).add (iB.const_mul (h^2)))) pt
    have I' : ∫ x, (φ h y y'+(h*l (V x)+h^2*B' (V x) (V x))) ∂π = φ h y y'+(h*∫ x, l (V x) ∂π+h^2*∫ x, B' (V x) (V x) ∂π) := by
      rw [integral_add (f := fun _ => φ h y y') (g := fun x => h*l (V x)+h^2*B' (V x) (V x)) (integrable_const _) ((il.const_mul h).add (iB.const_mul (h^2))),
        integral_add (f := fun x => h*l (V x)) (g := fun x => h^2*B' (V x) (V x)) (il.const_mul h) (iB.const_mul (h^2)), integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]
    have I := I.trans_eq I'
    have J := hst y hy y' hy' π pπ m₁ m₂
    have L₁ := Swift.lin d₁ d₂ (by positivity : 0 ≤ ε₁*h) (hme y hy) (hme y' hy') n₁ n₂ m₁ m₂ l (by positivity : 0 ≤ N₁) hl₁
    have L₂ := qu B' N N0 fun w => (hN w w).trans_eq (by ring)
    have tz : T z ≤ T 0+ε₁ := by
      have := hδ₂ (x := z) (by rw [dist_zero_right]; linarith [zη.trans (min_le_right (δ/2) (δ₂/2))])
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    change _ ≤ m₀⁻¹*(m*T z)+_ at L₂
    have L₃ : m₀⁻¹*(m*T z) ≤ m₀⁻¹*(m*(T 0+ε₁)) := by gcongr
    have fin : 0 ≤ h^2*(4*N₁*ε₁+m₀⁻¹*(m*(T 0+ε₁))+C₄*h) := by
      have a₁ := mul_le_mul_of_nonneg_left L₁ h0.le
      have a₂ := mul_le_mul_of_nonneg_left (L₂.trans (add_le_add_left L₃ _)) (sq_nonneg h)
      have a₃ : 0 ≤ h*∫ x, l (V x) ∂π+h^2*∫ x, B' (V x) (V x) ∂π+C₃*h^3 := by linarith
      refine a₃.trans ?_
      refine (add_le_add_left (add_le_add a₁ a₂) _).trans_eq ?_
      simp only [C₄, v]; ring
    have := nonneg_of_mul_nonneg_right fin (by positivity)
    nlinarith
  rw [← T0]
  by_contra neg
  rw [not_le] at neg
  have K0 : 0 < 4*N₁+m₀⁻¹*m+C₄+1 := by positivity
  have a0 : 0 < m₀⁻¹*m := by positivity
  have n0 : 0 < -T 0 := by linarith
  have h2 : 0 < m₀⁻¹*m*(-T 0)/2/(4*N₁+m₀⁻¹*m+C₄+1) := by positivity
  have := key _ h2
  set e := m₀⁻¹*m*(-T 0)/2/(4*N₁+m₀⁻¹*m+C₄+1) with he
  have h1 : e*(4*N₁+m₀⁻¹*m+C₄+1) = m₀⁻¹*m*(-T 0)/2 := by rw [he]; exact div_mul_cancel₀ _ K0.ne'
  have h3 : m₀⁻¹*m*T 0 < 0 := mul_neg_of_pos_of_neg a0 neg
  nlinarith
end HarmonicMaps
