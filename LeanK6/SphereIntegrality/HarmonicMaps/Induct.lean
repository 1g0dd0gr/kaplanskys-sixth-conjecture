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

public import LeanK6.SphereIntegrality.HarmonicMaps.Reduce
public import LeanK6.SphereIntegrality.HarmonicMaps.Attach
public import LeanK6.SphereIntegrality.HarmonicMaps.CommonBound

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The local form of a harmonic map

Near each point a harmonic map to the space of norms is split by a direct sum. To
first order only the block volumes vary. Induction on the dimension gives the
`LocalForm` of `LeanK6/SphereIntegrality/HarmonicMaps/Exact.lean` at the origin.
-/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum MeasureTheory Filter Topology Metric

section Forms
variable {E : Type} [NormedAddCommGroup E] {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W]
  [Module K W] {n : ℕ} {u : E → Bld K W n}

theorem LocalForm.congr {v : E → Bld K W n} (h : LocalForm u 0) {s : ℝ} (s0 : 0 < s) (e : ∀ x ∈ ball (0 : E) s, u x = v x) :
    LocalForm v 0 := by
  obtain ⟨ι, fι, dι, V, hV, κ, β, ⟨R, R0, al⟩, h⟩ := h
  refine ⟨ι, fι, dι, V, hV, κ, β, ⟨min R s, lt_min R0 s0, fun x hx => ?_⟩, fun ε ε0 => ?_⟩
  · rw [← e x (ball_subset_ball (min_le_right _ _) hx)]
    exact al x (ball_subset_ball (min_le_left _ _) hx)
  · obtain ⟨r, r0, h⟩ := h ε ε0
    refine ⟨min r s, lt_min r0 s0, fun x hx x' hx' => ?_⟩
    rw [← e x (ball_subset_ball (min_le_right _ _) hx), ← e x' (ball_subset_ball (min_le_right _ _) hx')]
    exact h x (ball_subset_ball (min_le_left _ _) hx) x' (ball_subset_ball (min_le_left _ _) hx')

theorem LocalForm.move {y : E} (h : LocalForm (fun x => u (y+x)) 0) : LocalForm u y := by
  obtain ⟨ι, fι, dι, V, hV, κ, β, ⟨R, R0, al⟩, h⟩ := h
  have m {x : E} {r : ℝ} (hx : x ∈ ball y r) : x-y ∈ ball (0 : E) r := by
    rwa [mem_ball_zero_iff, ← mem_ball_iff_norm]
  refine ⟨ι, fι, dι, V, hV, κ, β, ⟨R, R0, fun x hx => ?_⟩, fun ε ε0 => ?_⟩
  · have := al _ (m hx)
    simpa only [add_sub_cancel] using this
  · obtain ⟨r, r0, h⟩ := h ε ε0
    refine ⟨r, r0, fun x hx x' hx' => ?_⟩
    have := h _ (m hx) _ (m hx')
    simpa only [add_sub_cancel, sub_sub_sub_cancel_right] using this

/-- A map which to first order only moves the volume. -/
theorem one_block (b : Basis (Fin n) K W)
    (h : ∀ ε > 0, ∃ r > 0, ∀ x ∈ ball (0 : E) r, ∀ x' ∈ ball (0 : E) r, dist (Bld.unit b (u x)) (Bld.unit b (u x')) ≤ ε*‖x-x'‖) :
    LocalForm u 0 := by
  let B : Basis (Σ _ : Unit, Fin n) K W := b.reindex (Equiv.uniqueSigma fun _ : Unit => Fin n).symm
  have hV := span_internal (κ := fun _ : Unit => n) B
  have li (a : Unit) : LinearIndependent K fun i : Fin n => B ⟨a, i⟩ :=
    B.linearIndependent.comp (fun i : Fin n => (⟨a, i⟩ : Σ _ : Unit, Fin n)) fun i i' h => by simpa using h
  let β (a : Unit) := Basis.span (li a)
  have al (x : Bld K W n) : Along hV (fun _ : Unit => n) x := (along_iff hV β x).mpr fun v a => by
    rw [Fintype.sum_unique]
  refine ⟨Unit, inferInstance, inferInstance, _, hV, fun _ => n, β, ⟨1, one_pos, fun x _ => al _⟩, fun ε ε0 => ?_⟩
  obtain ⟨r, r0, h⟩ := h ε ε0
  refine ⟨r, r0, fun x hx x' hx' => ?_⟩
  obtain ⟨C, hC⟩ := lvol_change b (hV.collectedBasis β)
  have vol (x : Bld K W n) : bvol β x.val () = lvol b x.val+C := by
    obtain ⟨y, w, hw⟩ := al x
    have := vol_total hV β y w
    rw [← hw, hC] at this
    rw [← this, Fintype.sum_unique]
  rw [dist_unit b, Fintype.sum_unique]
  change _ ≤ (n : ℝ)⁻¹*(bvol β (u x).val ()-bvol β (u x').val ())^2+_
  rw [vol, vol, add_sub_add_right_eq_sub, add_comm]
  exact add_le_add_right (pow_le_pow_left₀ dist_nonneg (h x hx x' hx') 2) _
end Forms

section Induction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {η : Type} [Fintype η] [DecidableEq η] (o : OrthonormalBasis η ℝ E)

theorem Geo.mono {σ : E → E →L[ℝ] E} {w : E → ℝ} {R r : ℝ} (g : Geo μ o σ w R) (r0 : 0 < r) (h : r ≤ R) : Geo μ o σ w r := by
  obtain ⟨A, A0, h₁, h₂⟩ := g.lip
  have s := ball_subset_ball (x := (0 : E)) h
  exact ⟨r0, g.cσ, g.cw, g.oneσ, g.onew, ⟨A, A0, fun x hx x' hx' => h₁ x (s hx) x' (s hx'), fun x hx x' hx' => h₂ x (s hx) x' (s hx')⟩,
    fun a => (g.div a).mono μ o s⟩

theorem flat_geo [Nontrivial E] {R : ℝ} (R0 : 0 < R) : Geo μ o (fun _ => 1) (fun _ => 1) R :=
  ⟨R0, continuous_const, continuous_const, rfl, rfl, ⟨0, le_rfl, fun x _ x' _ => by simp, fun x _ x' _ => by simp⟩,
    fun a => flat_const μ o _ a⟩

theorem HMap.trim {Y : Type*} [MetricSpace Y] [Hadamard Y] {σ : E → E →L[ℝ] E} {w : E → ℝ} {R s : ℝ} {u : E → Y}
    (h : HMap μ o σ w R u) (s0 : 0 < s) (sR : s ≤ R) : HMap μ o σ w s fun x => u (HMap.retr s x) := by
  obtain ⟨Λ, Λ0, hΛ⟩ := h.lip
  refine (h.mono μ o sR).congr μ o ⟨Λ*2, by positivity, fun x x' => (hΛ _ _).trans ?_⟩ fun x hx => ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (HMap.retr_lip s0 x x') Λ0
  · rw [HMap.retr_in s0 (mem_ball_zero_iff.mp hx).le]

/-- The local form assertion for norms in dimension `n`. -/
def Claim (n : ℕ) : Prop := ∀ (K k : Type) [NormedField K] [NormedField k] [IsUltrametricDist K] [IsUltrametricDist k]
  [ProperSpace K] [ProperSpace k] [Finite k] (_ : Residue K k) (W : Type) [AddCommGroup W] [Module K W] (σ : E → E →L[ℝ] E)
  (w : E → ℝ) (R : ℝ) (u : E → Bld K W n), Geo μ o σ w R → HMap μ o σ w R u → LocalForm u 0

variable {K k : Type} [NormedField K] [NormedField k] [IsUltrametricDist K] [IsUltrametricDist k] [ProperSpace K]
  [ProperSpace k] [Finite k] (r : Residue K k) {W : Type} [AddCommGroup W] [Module K W] {n : ℕ} {σ : E → E →L[ℝ] E}
  {w : E → ℝ} {R : ℝ} {u : E → Bld K W n}

include r in
/-- A split map has a local form when the maps to the blocks have local forms. -/
theorem split_form (geo : Geo μ o σ w R) (h : HMap μ o σ w R u) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W}
    (hV : IsInternal V) {κ : ι → ℕ} (β : ∀ a, Basis (Fin (κ a)) K (V a)) (cl : ∀ a, Claim μ o (κ a)) {R' : ℝ} (R'0 : 0 < R')
    (al : ∀ x ∈ ball (0 : E) R', Along hV κ (u x)) : LocalForm u 0 := by
  let s := min R (R'/2)
  have s0 : 0 < s := lt_min geo.pos (by positivity)
  let v (x : E) := u (HMap.retr s x)
  have hv : HMap μ o σ w s v := h.trim μ o s0 (min_le_left _ _)
  have av (x) : Along hV κ (v x) := al _ (mem_ball_zero_iff.mpr ((HMap.retr_norm s0 x).trans_lt
    ((min_le_right _ _).trans_lt (by linarith))))
  refine LocalForm.congr (u := v) ?_ s0 fun x hx => by simp only [v, HMap.retr_in s0 (mem_ball_zero_iff.mp hx).le]
  have H (a) : LocalForm (fun x => Bld.res (β a) (v x)) 0 := by
    refine cl a K k r (V a) σ w s _ (geo.mono μ o s0 (min_le_left _ _)) ?_
    refine hv.map μ o (along_mid hV) av (Φ := Bld.res (β a)) zero_le_one (fun x hx y hy => ?_) fun x hx y hy => res_mid hV β hx hy a
    rw [one_mul]
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [dist_blocks hV β hx hy]
    exact single_le_sum (f := fun a => dist (Bld.res (β a) x) (Bld.res (β a) y)^2) (fun _ _ => sq_nonneg _) (mem_univ a)
  choose J fJ dJ U hU m γ hR hr using H
  choose ρ ρ0 hρ using hR
  have hT := part_internal hV hU γ
  obtain ⟨ρ', ρ'0, hρ'⟩ := common_bound ρ0
  refine ⟨Σ a, J a, inferInstance, inferInstance, Part U, hT, fun p => m p.1 p.2, partBasis γ,
    ⟨ρ', ρ'0, fun x hx => part_along hV β hU γ hT (av x) fun a => hρ a x (ball_subset_ball (hρ' a) hx)⟩, fun ε ε0 => ?_⟩
  let N : ℝ := Fintype.card ι
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  choose d d0 hd using fun a => hr a (ε/(N+1)) (by positivity)
  obtain ⟨d', d'0, hd'⟩ := common_bound d0
  refine ⟨d', d'0, fun x hx x' hx' => ?_⟩
  rw [dist_blocks hV β (av x) (av x')]
  refine (sum_le_sum fun a _ => hd a x (ball_subset_ball (hd' a) hx) x' (ball_subset_ball (hd' a) hx')).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_sigma]
  refine add_le_add (le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)) ?_
  · rw [part_vol β γ (v x) ⟨a, b⟩, part_vol β γ (v x') ⟨a, b⟩]
  · have e : (ε/(N+1)*‖x-x'‖)^2 = (ε*‖x-x'‖)^2/(N+1)^2 := by field_simp
    change N*_ ≤ _
    rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem block_lt {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}
    (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Fin n) K W) [Nontrivial ι] (pos : ∀ a, 0 < κ a) (a : ι) : κ a < n := by
  have c := Fintype.card_congr ((hV.collectedBasis β).indexEquiv b)
  rw [Fintype.card_sigma, Fintype.card_fin] at c
  simp only [Fintype.card_fin] at c
  obtain ⟨a', ne⟩ := exists_ne a
  rw [← c]
  exact single_lt_sum ne (mem_univ a) (mem_univ a') (pos a') fun _ _ _ => Nat.zero_le _

theorem unit_vertex [NeZero n] (b : Basis (Fin n) K W) (c : ℝ) : Bld.unit b (Bld.shift c (Bld.pt b 0)) = Bld.pt b 0 := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Bld.unit, Bld.shift_pt, lvol_pt, Bld.shift_pt, Basis.det_self, norm_one, Real.log_one]
  congr 1
  funext i
  simp only [Pi.zero_apply, zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
  field_simp
  ring

theorem conv_closedBall (y : Bld K W n) {ε : ℝ} (ε0 : 0 ≤ ε) : Conv (closedBall y ε) := fun p hp q hq => by
  rw [mem_closedBall] at hp hq ⊢
  have c := cat p q y
  refine abs_le_of_sq_le_sq' ?_ ε0 |>.2
  have a := pow_le_pow_left₀ dist_nonneg hp 2
  have b := pow_le_pow_left₀ dist_nonneg hq 2
  nlinarith [sq_nonneg (dist p q)]

variable [Nontrivial E]

/-- The step of the induction at a vertex. -/
theorem vertex_form [NeZero n] (cl : ∀ m < n, Claim μ o m) (geo : Geo μ o σ w R) (h : HMap μ o σ w R u) (b : Basis (Fin n) K W)
    (centre : u 0 = Bld.pt b 0) (vol : ∀ x, lvol b (u x).val = 0) {Λ : ℝ} (Λ0 : 0 < Λ) (loc : LocLip u Λ)
    (near : ∀ x, dist (u x) (Bld.pt b 0) ≤ r.ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (V : ι → Submodule K W) (hV : IsInternal V) (κ : ι → ℕ),
      Nontrivial ι ∧ (∀ a, 0 < κ a) ∧ ∃ R' > 0, ∀ x ∈ ball (0 : E) R', Along hV κ (u x) := by
  let u' (x : E) := r.map b (u x)
  have hu' : HMap μ o σ w R u' := h.map μ o (conv_closedBall _ r.pos.le) near (Φ := r.map b) zero_le_one
    (fun x hx y hy => by rw [one_mul, r.map_dist b hx hy]) fun x hx y hy => r.map_mid b hx hy
  have du (x x') : dist (u' x) (u' x') = dist (u x) (u x') := r.map_dist b (near x) (near x')
  have loc' : LocLip u' Λ := by simpa only [LocLip, du] using loc
  have c' : u' 0 = Bld.pt (r.rb b (F := b) rfl) 0 := by
    simp only [u', centre]
    exact r.map_pt b (F := b) rfl fun i => by simpa using r.pos.le
  obtain ⟨l, hl, v, lim, lipv, hv, at₀⟩ := blow_up μ o r.triv geo hu' c' Λ0 loc'
  obtain ⟨M, -, hM⟩ := h.lip
  have vol0 := vol_limit r b hM centre vol hl lim
  -- a value which is not a vertex
  obtain ⟨y, hy⟩ : ∃ y, ¬∃ (b : Basis (Fin n) k (Fin n → k)) (c : ℝ), v y = Bld.shift c (Bld.pt b 0) := by
    by_contra! no
    have one (y : E) : v y = Bld.pt (Pi.basisFun k (Fin n)) 0 := by
      obtain ⟨b', c, hc⟩ := no y
      have a := vol0 y
      have e : Bld.pt b' 0 = Bld.pt (Pi.basisFun k (Fin n)) 0 := Bld.pt_eq.mpr (triv_same r.triv _ _)
      rw [hc, e, lvol_shift, lvol_pt, Basis.det_self, norm_one, Real.log_one] at a
      simp only [Pi.zero_apply, sum_const_zero, sub_zero, zero_add] at a
      have c0 := (mul_eq_zero.mp a).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))
      rw [hc, e, c0, Bld.shift_pt]
      congr 1; funext i; simp
    obtain ⟨z, e, -, e0, -, le⟩ := at₀ 1 one_pos (Λ/2) (by positivity)
    rw [one, one, dist_self] at le
    have := norm_pos_iff.mpr e0
    nlinarith
  have form : LocalForm v y := by
    obtain ⟨ι, _, _, V, hV, κ, β, nt, pos, ε, ε0, near⟩ := (vertex_or_split (v y)).resolve_left hy
    refine LocalForm.move ?_
    have hv' : HMap μ o (fun _ => 1) (fun _ => 1) 1 fun x => v (y+x) := by
      have := (hv (‖y‖+1)).affine μ o y (s := 1) (R' := 1) one_pos fun z hz => by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [one_smul]; exact (norm_add_le _ _).trans_lt (by linarith)
      simpa only [one_smul] using this
    refine split_form μ o (Residue.self r.triv) (flat_geo μ o one_pos) hv' hV β
      (fun a => cl _ (block_lt hV β (Pi.basisFun k (Fin n)) pos a)) (R' := ε/Λ) (by positivity) fun x hx => near _ ?_
    refine (lipv _ _).trans ?_
    rw [add_sub_cancel_left]
    rw [mem_ball_zero_iff, lt_div_iff₀ Λ0] at hx
    linarith
  obtain ⟨e, he, -, line⟩ := tangent μ o Λ0 lipv (fun F c L ψ sm cs t p => by
      obtain ⟨R', hR'⟩ := cs.isCompact.isBounded.subset_ball (0 : E)
      exact (hv R').sub F ⟨c, L⟩ ψ sm cs hR' p)
    (fun y y' => by
      have := (hv (‖y‖+‖y'‖+1)).vis _ test_dist (LinearIsometryEquiv.refl ℝ E) y (by
        rw [mem_ball_zero_iff]; linarith [norm_nonneg y']) y' (by rw [mem_ball_zero_iff]; linarith [norm_nonneg y])
      exact this) vol0 form at₀
  exact split_near μ o r b geo h centre vol Λ0 loc hl lim lipv he line

/-- Near each point a harmonic map to the norms has a local form. -/
theorem claim (n : ℕ) : Claim μ o n := by
  induction n using Nat.strong_induction_on with
  | _ n cl =>
  intro K k _ _ _ _ _ _ _ r W _ _ σ w R u geo h
  obtain ⟨b₀, -, -⟩ := (u 0).2
  rcases Nat.eq_zero_or_pos n with z | n0
  · subst z
    refine one_block b₀ fun ε ε0 => ⟨1, one_pos, fun x _ x' _ => ?_⟩
    have : dist (Bld.unit b₀ (u x)) (Bld.unit b₀ (u x')) = 0 := by
      obtain ⟨b, p, q, h₁, h₂⟩ := Bld.exists_common (Bld.unit b₀ (u x)) (Bld.unit b₀ (u x'))
      rw [h₁, h₂, Bld.dist_pt]; simp
    rw [this]; positivity
  have : NeZero n := ⟨n0.ne'⟩
  rcases vertex_or_split (u 0) with ⟨b, c, hc⟩ | ⟨ι, _, _, V, hV, κ, β, nt, pos, ε, ε0, near⟩
  · -- the normalized map
    let u₁ (x : E) := Bld.unit b (u x)
    have h₁ : HMap μ o σ w R u₁ := h.map μ o (C := Set.univ) (fun _ _ _ _ => trivial) (fun _ => trivial) (Φ := Bld.unit b)
      zero_le_one (fun x _ y _ => by rw [one_mul]; exact unit_le b x y) fun x _ y _ => unit_mid b x y
    have c₁ : u₁ 0 = Bld.pt b 0 := by simp only [u₁, hc]; exact unit_vertex b c
    rcases exists_locLip h₁.lip with ⟨Λ, Λ0, loc⟩ | small
    · obtain ⟨M, M0, hM⟩ := h₁.lip
      let s := min R (r.ε/(M+1))
      have s0 : 0 < s := lt_min geo.pos (div_pos r.pos (by positivity))
      let u₂ (x : E) := u₁ (HMap.retr s x)
      have e₂ {x : E} (hx : x ∈ ball (0 : E) s) : u₂ x = u₁ x := by
        simp only [u₂, HMap.retr_in s0 (mem_ball_zero_iff.mp hx).le]
      have h₂ : HMap μ o σ w s u₂ := h₁.trim μ o s0 (min_le_left _ _)
      have loc₂ : LocLip u₂ Λ := by
        refine ⟨fun ε ε0 => ?_, fun ε ε0 t t0 => ?_⟩
        · obtain ⟨t, t0, ht⟩ := loc.1 ε ε0
          refine ⟨min t s, lt_min t0 s0, fun x hx x' hx' => ?_⟩
          rw [e₂ (ball_subset_ball (min_le_right _ _) hx), e₂ (ball_subset_ball (min_le_right _ _) hx')]
          exact ht x (ball_subset_ball (min_le_left _ _) hx) x' (ball_subset_ball (min_le_left _ _) hx')
        · obtain ⟨x, hx, x', hx', ht⟩ := loc.2 ε ε0 (min t s) (lt_min t0 s0)
          refine ⟨x, ball_subset_ball (min_le_left _ _) hx, x', ball_subset_ball (min_le_left _ _) hx', ?_⟩
          rw [e₂ (ball_subset_ball (min_le_right _ _) hx), e₂ (ball_subset_ball (min_le_right _ _) hx')]
          exact ht
      obtain ⟨ι, _, _, V, hV, κ, nt, pos, R', R'0, al⟩ := vertex_form μ o r cl (geo.mono μ o s0 (min_le_left _ _)) h₂ b
        ((e₂ (mem_ball_self s0)).trans c₁) (fun x => lvol_unit b _) Λ0 loc₂ fun x => by
          rw [← c₁]
          refine (hM _ _).trans ?_
          rw [sub_zero]
          calc M*‖HMap.retr s x‖ ≤ (M+1)*(r.ε/(M+1)) :=
                mul_le_mul (by linarith) ((HMap.retr_norm s0 x).trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
            _ = r.ε := mul_div_cancel₀ _ (by positivity)
      obtain ⟨y, -, -⟩ := al 0 (mem_ball_self R'0)
      refine split_form μ o r geo h hV y (fun a => cl _ (block_lt hV y b pos a)) (lt_min R'0 s0) fun x hx => ?_
      have := al x (ball_subset_ball (min_le_left _ _) hx)
      rw [e₂ (ball_subset_ball (min_le_right _ _) hx)] at this
      exact along_shift hV _ this
    · exact one_block b small
  · obtain ⟨M, M0, hM⟩ := h.lip
    refine split_form μ o r geo h hV β (fun a => cl _ (block_lt hV β b₀ pos a)) (R' := ε/(M+1)) (by positivity) fun x hx => near _ ?_
    refine (hM _ _).trans ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hx
    rw [sub_zero]
    nlinarith [norm_nonneg x]
end Induction
end HarmonicMaps
