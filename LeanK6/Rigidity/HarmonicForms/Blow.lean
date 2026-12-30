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

public import LeanK6.Rigidity.HarmonicForms.Continuity
public import LeanK6.Rigidity.HarmonicForms.Strong

@[expose] public section

set_option autoImplicit false

/-! §4.1. Sequences of metrics with bounded tension whose distance from a
fixed metric is unbounded. The directions in which the metrics grow more
slowly than the bound form an invariant subspace. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

theorem hess_mul {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → ℝ} {x : W}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) (ξ : W) :
    hess (fun x => c*f x) x ξ ξ = c*hess f x ξ ξ := by
  have T₁ := twice_line (contDiffAt_const.mul hf : ContDiffAt ℝ 2 (fun x => c*f x) x) ξ
  exact (T₁.unique ((twice_line hf ξ).const_smul c)).2

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W} {P : Pair Γ J}

variable (N) in
/-- Any two points are joined by a chain of charts. -/
def Linked : Prop := ∀ S : Set X, S.Nonempty → (∀ (g : Γ) (i : N.ι), ∀ x ∈ ball (0 : W) 1,
  ∀ y ∈ ball (0 : W) 1, g • N.c i x ∈ S → g • N.c i y ∈ S) → S = univ

/-- There are no invariant subspaces. -/
def _root_.LeanK6.PeriodMaps.Harmonic.Elliptic.Pair.Irred (P : Pair Γ J) : Prop :=
  ∀ S : Submodule ℝ E, (∀ g, ∀ v ∈ S, P.ρ g v ∈ S) → (∀ v ∈ S, J v ∈ S) → S = ⊥ ∨ S = ⊤

/-- Metrics with bounded tension and unbounded distance from a fixed metric. -/
structure Blow (𝒰 : Ultrafilter ℕ) (M : N.sect P.twist) where
  H : ℕ → N.sect P.twist
  l : ℕ → ℝ
  F : ℝ
  hM : ∀ p, M.1 p ∈ Pos J
  F0 : 0 ≤ F
  tense : ∀ m, Tense (H m) F
  close : ∀ m, Close M (H m) (l m)
  one : ∀ m, 1 ≤ l m
  inf : Tendsto l 𝒰 atTop

namespace Blow
variable {𝒰 : Ultrafilter ℕ} {M : N.sect P.twist} (B : Blow 𝒰 M)

theorem pos (m : ℕ) (p : X) : (B.H m).1 p ∈ Pos J := (B.tense m).choose p

/-- The metrics grow more slowly than the bound along a sequence of vectors. -/
def Small (p : X) (v : ℕ → E) : Prop :=
  ∃ s, s < 1 ∧ ∀ᶠ m in (𝒰 : Filter ℕ), ⟪op ((B.H m).1 p) (v m),v m⟫ ≤ Real.exp (s*B.l m)

variable {B}

theorem Small.act {g : Γ} {p : X} {v : ℕ → E} :
    B.Small (g • p) v ↔ B.Small p fun m => P.ρ g⁻¹ (v m) := by
  simp only [Small,move_form]

/-- The strong maximum principle in one chart. -/
theorem Small.near (i : N.ι) {x y : W} (hy : y ∈ closedBall (0 : W) 1) (xy : ‖x-y‖ < 1) {v : ℕ → E}
    {D : ℝ} (hv : ∀ᶠ m in (𝒰 : Filter ℕ), ‖v m‖ ≤ D) (h : B.Small (N.c i y) v) :
    B.Small (N.c i x) v := by
  obtain ⟨s,s1,hs⟩ := h
  obtain ⟨r,C,r0,r1,C0,hr⟩ := spread_bound B.hM
  have F0 := B.F0
  have κ0 := N.pos i
  obtain ⟨β,θ,δ,β0,θ0,δ0,strong⟩ := exists_strong W (C := C*(2+B.F)) (η := 1-s) (r := r)
    (by positivity) (by linarith) r0 r1
  set A := N.nm P.twist 0 M
  have A0 : 0 ≤ A := apply_nonneg _ _
  set a := A*D^2+1 with ha
  have a1 : 1 ≤ a := by have : 0 ≤ A*D^2 := by positivity
                        linarith
  have la : 0 ≤ Real.log a := Real.log_nonneg a1
  set ψ := Real.exp (-β*‖x-y‖^2)-Real.exp (-β) with hψ
  have ψ0 : 0 < ψ := sub_pos.mpr (Real.exp_lt_exp.mpr (by
    have : ‖x-y‖^2 < 1 := pow_lt_one₀ (norm_nonneg _) xy two_ne_zero
    nlinarith))
  have hy1 := mem_closedBall_zero_iff.mp hy
  have c2 : closedBall y 1 ⊆ closedBall (0 : W) 2 := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_closedBall_zero_iff]
    calc ‖z‖ = ‖(z-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-y‖+‖y‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  refine ⟨1-θ*ψ/2,by have := mul_pos θ0 ψ0
                     linarith,?_⟩
  filter_upwards [hs,hv,B.inf.eventually_ge_atTop (2*Real.log a/(θ*ψ)),
    B.inf.eventually_ge_atTop (B.F/N.κ i/δ)] with m hm vD l₁ l₂
  have l1 := B.one m
  set l := B.l m
  have l0 : 0 < l := by linarith
  rcases eq_or_ne (v m) 0 with v0 | v0
  · rw [v0,map_zero,inner_zero_left]; exact (Real.exp_pos _).le
  have pos : ∀ x ∈ ball (0 : W) 4, inChart (B.H m) i x ∈ Pos J := fun x _ => B.pos m _
  have sm := log_smooth ((B.H m).2.1 i) pos v0
  have sm' : ContDiffOn ℝ ∞ (fun x => l⁻¹*Real.log ⟪op ((B.H m).1 (N.c i x)) (v m),v m⟫)
      (ball 0 4) := contDiffOn_const.mul sm
  have D0 : 0 ≤ D := (norm_nonneg _).trans vD
  have main := strong (N.a i) y (fun x => l⁻¹*Real.log ⟪op ((B.H m).1 (N.c i x)) (v m),v m⟫)
    (ball 0 4) (1+l⁻¹*Real.log a) isOpen_ball (c2.trans two_sub) sm'
    (fun z hz => by
      have hz3 : z ∈ closedBall (0 : W) 3 := closedBall_subset_closedBall (by norm_num) (c2 hz)
      exact ⟨(N.mild i).symm z hz3,(N.mild i).low z hz3,(N.mild i).up z hz3⟩)
    (fun z hz => by
      have p := B.pos m (N.c i z) (v m) v0
      have b₁ := (B.close m (N.c i z) (v m)).1
      have b₂ := (le_abs_self _).trans (form_le (M.1 (N.c i z)) (v m))
      have b₃ : ‖M.1 (N.c i z)‖ ≤ A := (nm_spec M 0 i).point (c2 hz)
      have b₄ : ⟪op ((B.H m).1 (N.c i z)) (v m),v m⟫ ≤ Real.exp l*a := by
        refine b₁.trans (mul_le_mul_of_nonneg_left (b₂.trans ?_) (Real.exp_pos _).le)
        have : ‖M.1 (N.c i z)‖*‖v m‖^2 ≤ A*D^2 := by gcongr
        linarith
      have b₅ := Real.log_le_log p b₄
      rw [Real.log_mul (Real.exp_pos _).ne' (by linarith),Real.log_exp] at b₅
      calc _ ≤ l⁻¹*(l+Real.log a) := mul_le_mul_of_nonneg_left b₅ (by positivity)
        _ = _ := by field_simp)
    (fun z hz => by
      have p := B.pos m (N.c i z) (v m) v0
      have q := B.pos m (N.c i y) (v m) v0
      have b := hr (B.H m) B.F l F0 l0.le (B.tense m) (B.close m) i y
        (closedBall_subset_closedBall (by norm_num) hy) z hz (v m)
      have b' := Real.log_le_log p b
      rw [Real.log_mul (Real.exp_pos _).ne' q.ne',Real.log_exp] at b'
      have n0 := norm_nonneg (z-y)
      have e : l⁻¹*(C*(1+B.F+l)*‖z-y‖) ≤ C*(2+B.F)*‖z-y‖ := by
        rw [inv_mul_le_iff₀ l0]
        have : 1+B.F+l ≤ l*(2+B.F) := by nlinarith
        calc C*(1+B.F+l)*‖z-y‖ ≤ C*(l*(2+B.F))*‖z-y‖ := by gcongr
          _ = _ := by ring
      calc _ ≤ l⁻¹*(C*(1+B.F+l)*‖z-y‖+Real.log ⟪op ((B.H m).1 (N.c i y)) (v m),v m⟫) :=
            mul_le_mul_of_nonneg_left b' (by positivity)
        _ = l⁻¹*(C*(1+B.F+l)*‖z-y‖)+l⁻¹*Real.log ⟪op ((B.H m).1 (N.c i y)) (v m),v m⟫ :=
            mul_add _ _ _
        _ ≤ _ := by linarith)
    (by
      have q := B.pos m (N.c i y) (v m) v0
      have b := Real.log_le_log q hm
      rw [Real.log_exp] at b
      have : l⁻¹*Real.log ⟪op ((B.H m).1 (N.c i y)) (v m),v m⟫ ≤ s := by
        rw [inv_mul_le_iff₀ l0]; linarith
      have : 0 ≤ l⁻¹*Real.log a := by positivity
      linarith)
    (fun z hz ξ hξ => by
      have hz4 := two_sub (c2 hz)
      have b := log_low isOpen_ball ((B.H m).2.1 i) pos hz4 ((B.tense m).tame i hz4) hξ v0
      have e := fun k => hess_mul (smooth_at isOpen_ball sm hz4 2) l⁻¹ (ξ k)
      rw [Finset.sum_congr rfl fun k _ => e k,← Finset.mul_sum]
      have b' : B.F/N.κ i ≤ δ*l := by
        have := (div_le_iff₀ δ0).mp l₂
        linarith
      calc -δ = l⁻¹*(-(δ*l)) := by field_simp
        _ ≤ l⁻¹*(-(B.F/N.κ i)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity))
    x (mem_closedBall_iff_norm.mpr xy.le)
  have p := B.pos m (N.c i x) (v m) v0
  have fin : l⁻¹*Real.log ⟪op ((B.H m).1 (N.c i x)) (v m),v m⟫ ≤ 1-θ*ψ/2 := by
    have : l⁻¹*Real.log a ≤ θ*ψ/2 := by
      rw [inv_mul_le_iff₀ l0]
      have := (div_le_iff₀ (mul_pos θ0 ψ0)).mp l₁
      linarith
    change _ ≤ _-θ*ψ at main
    linarith
  rw [inv_mul_le_iff₀ l0] at fin
  calc _ = Real.exp (Real.log ⟪op ((B.H m).1 (N.c i x)) (v m),v m⟫) := (Real.exp_log p).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The property does not depend on the point. -/
theorem Small.all (hN : N.Linked) {p : X} (q : X) {v : ℕ → E} {D : ℝ}
    (hv : ∀ᶠ m in (𝒰 : Filter ℕ), ‖v m‖ ≤ D) (h : B.Small p v) : B.Small q v := by
  have := hN {q | B.Small q v} ⟨p,h⟩ fun g i x hx y hy h => by
    have h' := Small.act.mp h
    have hv' : ∀ᶠ m in (𝒰 : Filter ℕ), ‖P.ρ g⁻¹ (v m)‖ ≤ ‖P.ρ g⁻¹‖*D := hv.mono fun m hm =>
      ((P.ρ g⁻¹).le_opNorm _).trans (by gcongr)
    have h₁ := h'.near i (ball_subset_closedBall hx) (x := 0) (by
      rw [zero_sub,norm_neg]; exact mem_ball_zero_iff.mp hx) hv'
    exact Small.act.mpr (h₁.near i (mem_closedBall_self zero_le_one) (x := y) (by
      rw [sub_zero]; exact mem_ball_zero_iff.mp hy) hv')
  exact (this ▸ mem_univ q : q ∈ {q | B.Small q v})

theorem Small.add {p : X} {v w : ℕ → E} (h : B.Small p v) (h' : B.Small p w) :
    B.Small p fun m => v m+w m := by
  obtain ⟨s,s1,hs⟩ := h
  obtain ⟨s',s1',hs'⟩ := h'
  set t := max s s'
  have t1 : t < 1 := max_lt s1 s1'
  refine ⟨(1+t)/2,by linarith,?_⟩
  filter_upwards [hs,hs',B.inf.eventually_ge_atTop (2*Real.log 4/(1-t))] with m h₁ h₂ h₃
  have l1 := B.one m
  set l := B.l m
  have para : ⟪op ((B.H m).1 p) (v m+w m),v m+w m⟫ ≤
      2*⟪op ((B.H m).1 p) (v m),v m⟫+2*⟪op ((B.H m).1 p) (w m),w m⟫ := by
    have := Pos.nonneg (B.pos m p) (v m-w m)
    rw [map_sub] at this
    rw [map_add]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at this ⊢
    linarith
  have e₁ : Real.exp (s*l) ≤ Real.exp (t*l) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have e₂ : Real.exp (s'*l) ≤ Real.exp (t*l) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  calc _ ≤ 4*Real.exp (t*l) := by linarith
    _ = Real.exp (Real.log 4+t*l) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have := (div_le_iff₀ (by linarith : 0 < 1-t)).mp h₃
      linarith)

theorem Small.smul {p : X} {v : ℕ → E} (c : ℝ) (h : B.Small p v) :
    B.Small p fun m => c • v m := by
  obtain ⟨s,s1,hs⟩ := h
  refine ⟨(1+s)/2,by linarith,?_⟩
  filter_upwards [hs,B.inf.eventually_ge_atTop (2*Real.log (c^2+1)/(1-s))] with m h₁ h₃
  have l1 := B.one m
  set l := B.l m
  have p₀ := Pos.nonneg (B.pos m p) (v m)
  have c0 : 0 < c^2+1 := by positivity
  rw [form_smul]
  calc _ ≤ (c^2+1)*Real.exp (s*l) := mul_le_mul (by linarith) h₁ p₀ c0.le
    _ = Real.exp (Real.log (c^2+1)+s*l) := by rw [Real.exp_add,Real.exp_log c0]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have := (div_le_iff₀ (by linarith : 0 < 1-s)).mp h₃
      linarith)

variable (B) in
/-- The limits of the directions of slower growth. -/
def weak (p : X) : Submodule ℝ E where
  carrier := {u | ∃ v : ℕ → E, Tendsto v 𝒰 (𝓝 u) ∧ B.Small p v}
  add_mem' := by
    rintro u u' ⟨v,hv,h⟩ ⟨v',hv',h'⟩
    exact ⟨_,hv.add hv',h.add h'⟩
  zero_mem' := ⟨fun _ => 0,tendsto_const_nhds,0,zero_lt_one,Eventually.of_forall fun m => by
    rw [map_zero,inner_zero_left]; exact (Real.exp_pos _).le⟩
  smul_mem' := by
    rintro c u ⟨v,hv,h⟩
    exact ⟨_,hv.const_smul c,h.smul c⟩

theorem bdd {v : ℕ → E} {u : E} (h : Tendsto v 𝒰 (𝓝 u)) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ‖v m‖ ≤ ‖u‖+1 :=
  (h.norm.eventually (gt_mem_nhds (lt_add_one ‖u‖))).mono fun _ hm => hm.le

theorem weak_act (hN : N.Linked) (p : X) (g : Γ) {u : E} (hu : u ∈ B.weak p) :
    P.ρ g u ∈ B.weak p := by
  obtain ⟨v,hv,h⟩ := hu
  have t : Tendsto (fun m => P.ρ g (v m)) 𝒰 (𝓝 (P.ρ g u)) :=
    ((P.ρ g).continuous.tendsto u).comp hv
  refine ⟨_,t,Small.all hN (p := g • p) p (bdd t) (Small.act.mpr ?_)⟩
  simp only [rep_inv]; exact h

theorem weak_J (iso : ∀ v w, ⟪J v,J w⟫ = ⟪v,w⟫) (p : X) {u : E} (hu : u ∈ B.weak p) :
    J u ∈ B.weak p := by
  obtain ⟨v,hv,s,s1,h⟩ := hu
  refine ⟨_,(J.continuous.tendsto u).comp hv,s,s1,h.mono fun m hm => ?_⟩
  change ⟪op ((B.H m).1 p) (J (v m)),J (v m)⟫ ≤ _
  rw [Form.comm,iso]; exact hm

/-- A sequence of points in the charts has a limit. -/
theorem exists_limit (𝒰 : Ultrafilter ℕ) (i : ℕ → N.ι) {x : ℕ → W}
    (hx : ∀ m, x m ∈ closedBall (0 : W) 1) : ∃ j, ∃ y ∈ closedBall (0 : W) 1,
      (∀ᶠ m in (𝒰 : Filter ℕ), i m = j) ∧ Tendsto x 𝒰 (𝓝 y) := by
  obtain ⟨j,hj⟩ := (𝒰.map i).eq_pure_of_finite
  obtain ⟨y,hy,t⟩ := (isCompact_closedBall (0 : W) 1).ultrafilter_le_nhds (𝒰.map x) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact Filter.mem_of_superset univ_mem fun m _ => hx m)
  refine ⟨j,y,hy,?_,t⟩
  have : ({j} : Set N.ι) ∈ 𝒰.map i := by rw [hj]; exact mem_singleton j
  exact this

/-- The growth at nearby points. -/
theorem spread (i : N.ι) {x : ℕ → W} {y : W} (hy : y ∈ closedBall (0 : W) 1)
    (hx : ∀ m, x m ∈ closedBall (0 : W) 1) (t : Tendsto x 𝒰 (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ w,
      ⟪op ((B.H m).1 (N.c i (x m))) w,w⟫ ≤ Real.exp (ε*B.l m)*⟪op ((B.H m).1 (N.c i y)) w,w⟫ ∧
      ⟪op ((B.H m).1 (N.c i y)) w,w⟫ ≤ Real.exp (ε*B.l m)*⟪op ((B.H m).1 (N.c i (x m))) w,w⟫ := by
  obtain ⟨r,C,r0,-,C0,hr⟩ := spread_bound B.hM
  have F0 := B.F0
  have d := (tendsto_iff_norm_sub_tendsto_zero.mp t)
  have s2 : closedBall (0 : W) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall (by norm_num)
  filter_upwards [d.eventually (gt_mem_nhds r0),
    d.eventually (gt_mem_nhds (show 0 < ε/(C*(2+B.F)+1) by positivity))] with m h₁ h₂ w
  have l1 := B.one m
  set l := B.l m
  have n0 := norm_nonneg (x m-y)
  have e : Real.exp (C*(1+B.F+l)*‖x m-y‖) ≤ Real.exp (ε*l) := by
    refine Real.exp_le_exp.mpr ?_
    have a : 1+B.F+l ≤ l*(2+B.F) := by nlinarith
    have b : (C*(2+B.F)+1)*‖x m-y‖ ≤ ε := by
      have := (lt_div_iff₀ (by positivity)).mp h₂
      linarith
    calc C*(1+B.F+l)*‖x m-y‖ ≤ C*(l*(2+B.F))*‖x m-y‖ := by gcongr
      _ = l*(C*(2+B.F)*‖x m-y‖) := by ring
      _ ≤ l*ε := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := mul_comm _ _
  constructor
  · refine (hr (B.H m) B.F l F0 (by linarith) (B.tense m) (B.close m) i y (s2 hy) (x m)
      (mem_closedBall_iff_norm.mpr h₁.le) w).trans ?_
    exact mul_le_mul_of_nonneg_right e (Pos.nonneg (B.pos m _) w)
  · have := hr (B.H m) B.F l F0 (by linarith) (B.tense m) (B.close m) i (x m) (s2 (hx m)) y
      (mem_closedBall_iff_norm.mpr (by rw [norm_sub_rev]; exact h₁.le)) w
    rw [norm_sub_rev] at this
    exact this.trans (mul_le_mul_of_nonneg_right e (Pos.nonneg (B.pos m _) w))

/-- If the bound is attained, then the growth is not slower in all directions. -/
theorem weak_ne_top (hN : N.Linked) (att : ∀ m, ∃ i, ∃ x ∈ closedBall (0 : W) 1, ∃ v : E, v ≠ 0 ∧
    ⟪op ((B.H m).1 (N.c i x)) v,v⟫ = Real.exp (B.l m)*⟪op (M.1 (N.c i x)) v,v⟫) (p : X) :
    B.weak p ≠ ⊤ := by
  intro all
  choose i x hx v v0 ev using att
  obtain ⟨j,y,hy,ij,ty⟩ := exists_limit 𝒰 i hx
  let u : ℕ → E := fun m => ‖v m‖⁻¹ • v m
  have pv := fun m => norm_pos_iff.mpr (v0 m)
  have nu : ∀ m, ‖u m‖ = 1 := fun m => by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (pv m).ne']
  have eu : ∀ m, op ((B.H m).1 (N.c (i m) (x m))) (u m) =
      Real.exp (B.l m) • op (M.1 (N.c (i m) (x m))) (u m) := fun m => by
    have z : op (Real.exp (B.l m) • M.1 (N.c (i m) (x m))-(B.H m).1 (N.c (i m) (x m))) (u m) = 0 :=
      null (fun w => by
        rw [op_sub,op_smul,inner_sub_left,real_inner_smul_left]
        linarith [(B.close m (N.c (i m) (x m)) w).1]) (by
        rw [op_sub,op_smul,inner_sub_left,real_inner_smul_left,form_smul,form_smul,ev]; ring)
    rw [op_sub,op_smul] at z
    exact (sub_eq_zero.mp z).symm
  obtain ⟨z,hz,tz⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds (𝒰.map u) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact Filter.mem_of_superset univ_mem fun m _ => mem_sphere_zero_iff_norm.mpr (nu m))
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp hz]; exact one_ne_zero)
  have mz : z ∈ B.weak p := by rw [all]; exact Submodule.mem_top
  obtain ⟨w,tw,hw⟩ := mz
  obtain ⟨s,s1,hs⟩ := Small.all hN (N.c j y) (bdd tw) hw
  -- the values of the fixed metric converge
  have cM : Tendsto (fun m => op (M.1 (N.c j (x m)))) 𝒰 (𝓝 (op (M.1 (N.c j y)))) :=
    (op.continuous.tendsto _).comp (((M.2.1 j).continuousOn.continuousAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by norm_num) hy))).tendsto.comp ty)
  set c := ⟪op (M.1 (N.c j y)) z,z⟫ with hc
  have c0 : 0 < c := B.hM _ z nz
  have ap : Tendsto (fun m => op (M.1 (N.c j (x m))) (u m)) 𝒰 (𝓝 (op (M.1 (N.c j y)) z)) :=
    ((continuous_fst.clm_apply continuous_snd :
      Continuous fun q : (E →L[ℝ] E) × E => q.1 q.2).tendsto _).comp (cM.prodMk_nhds tz)
  have t₁ : Tendsto (fun m => ⟪op (M.1 (N.c j (x m))) (u m),w m⟫) 𝒰 (𝓝 c) :=
    ap.inner tw
  have t₂ : Tendsto (fun m => ⟪op (M.1 (N.c j (x m))) (u m),u m⟫) 𝒰 (𝓝 c) :=
    ap.inner tz
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), False := by
    filter_upwards [ij,hs,spread (B := B) j hy hx ty (ε := (1-s)/2) (by linarith),
      t₁.eventually (lt_mem_nhds (show c/2 < c by linarith)),
      t₂.eventually (gt_mem_nhds (show c < 2*c by linarith)),
      B.inf.eventually_gt_atTop (2*Real.log (8/c)/(1-s))] with m e₁ e₂ e₃ e₄ e₅ e₆
    have eq := eu m
    rw [e₁] at eq
    have l1 := B.one m
    set l := B.l m
    have cs := cauchy (B.pos m (N.c j (x m))) (u m) (w m)
    rw [eq,real_inner_smul_left,real_inner_smul_left] at cs
    have g := (e₃ (w m)).1.trans (mul_le_mul_of_nonneg_left e₂ (Real.exp_pos _).le)
    rw [← Real.exp_add] at g
    set a := ⟪op (M.1 (N.c j (x m))) (u m),w m⟫
    set b := ⟪op (M.1 (N.c j (x m))) (u m),u m⟫
    have L0 := Real.exp_pos l
    have b0 : 0 < b := B.hM _ _ (norm_ne_zero_iff.mp (by rw [nu]; exact one_ne_zero))
    have k₁ : Real.exp l*(c/2)^2 ≤ 2*c*Real.exp ((1-s)/2*l+s*l) := by
      have : Real.exp l*(Real.exp l*(c/2)^2) ≤ Real.exp l*(2*c*Real.exp ((1-s)/2*l+s*l)) := by
        calc _ = (Real.exp l*(c/2))^2 := by ring
          _ ≤ (Real.exp l*a)^2 := by gcongr
          _ ≤ _ := cs
          _ ≤ Real.exp l*b*Real.exp ((1-s)/2*l+s*l) := mul_le_mul_of_nonneg_left g (by positivity)
          _ ≤ Real.exp l*(2*c)*Real.exp ((1-s)/2*l+s*l) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left this L0
    have k₂ : Real.exp l = Real.exp ((1-s)/2*l)*Real.exp ((1-s)/2*l+s*l) := by
      rw [← Real.exp_add]; congr 1; ring
    have k₃ : Real.exp ((1-s)/2*l) ≤ 8/c := by
      rw [k₂] at k₁
      have q := Real.exp_pos ((1-s)/2*l+s*l)
      have : Real.exp ((1-s)/2*l)*(c/2)^2 ≤ 2*c := by
        refine le_of_mul_le_mul_right ?_ q
        linarith
      rw [le_div_iff₀ c0]
      have h : c*(Real.exp ((1-s)/2*l)*c) ≤ c*8 := by linarith
      exact le_of_mul_le_mul_left h c0
    have k₄ : (1-s)/2*l ≤ Real.log (8/c) := (Real.le_log_iff_exp_le (by positivity)).mpr k₃
    have := (div_lt_iff₀ (by linarith : 0 < 1-s)).mp e₆
    linarith
  exact (ev.exists).choose_spec

/-- If no direction grows more slowly, then the metrics are large everywhere. -/
theorem large (hN : N.Linked) {p : X} (h : B.weak p = ⊥) : ∀ᶠ m in (𝒰 : Filter ℕ),
    ∀ i, ∀ x ∈ closedBall (0 : W) 1, ∀ w,
      Real.exp (B.l m/2)*‖w‖^2 ≤ ⟪op ((B.H m).1 (N.c i x)) w,w⟫ := by
  by_contra hc
  have hc := Ultrafilter.eventually_not.mpr hc
  have ex : ∀ m, ∃ i, ∃ x ∈ closedBall (0 : W) 1, ∃ w : E,
      (¬ ∀ i, ∀ x ∈ closedBall (0 : W) 1, ∀ w, Real.exp (B.l m/2)*‖w‖^2 ≤
        ⟪op ((B.H m).1 (N.c i x)) w,w⟫) →
          ⟪op ((B.H m).1 (N.c i x)) w,w⟫ < Real.exp (B.l m/2)*‖w‖^2 := fun m => by
    by_cases a : ∀ i, ∀ x ∈ closedBall (0 : W) 1, ∀ w, Real.exp (B.l m/2)*‖w‖^2 ≤
        ⟪op ((B.H m).1 (N.c i x)) w,w⟫
    · obtain ⟨-,i,-⟩ := N.cover p
      exact ⟨i,0,mem_closedBall_self zero_le_one,0,fun h => absurd a h⟩
    · have a' := a
      push Not at a'
      obtain ⟨i,x,hx,w,hw⟩ := a'
      exact ⟨i,x,hx,w,fun _ => hw⟩
  choose i x hx v hv using ex
  obtain ⟨j,y,hy,ij,ty⟩ := exists_limit 𝒰 i hx
  let u : ℕ → E := fun m => ‖v m‖⁻¹ • v m
  have v0 : ∀ᶠ m in (𝒰 : Filter ℕ), v m ≠ 0 := hc.mono fun m hm z => by
    have := hv m hm
    rw [z] at this
    simp at this
  have nu : ∀ᶠ m in (𝒰 : Filter ℕ), ‖u m‖ = 1 := v0.mono fun m hm => by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_pos_iff.mpr hm).ne']
  obtain ⟨z,hz,tz⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds (𝒰.map u) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact nu.mono fun m hm => mem_sphere_zero_iff_norm.mpr hm)
  have small : B.Small (N.c j y) u := by
    refine ⟨3/4,by norm_num,?_⟩
    filter_upwards [ij,hc,v0,spread (B := B) j hy hx ty (ε := 1/4) (by norm_num)] with m e₁ e₂ e₃ e₄
    have k := hv m e₂
    rw [e₁] at k
    have pw := norm_pos_iff.mpr e₃
    have k' : ⟪op ((B.H m).1 (N.c j (x m))) (u m),u m⟫ ≤ Real.exp (B.l m/2) := by
      rw [form_smul,inv_pow,inv_mul_le_iff₀ (by positivity)]
      linarith
    calc _ ≤ Real.exp (1/4*B.l m)*Real.exp (B.l m/2) :=
          (e₄ (u m)).2.trans (mul_le_mul_of_nonneg_left k' (Real.exp_pos _).le)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have mem : z ∈ B.weak p := ⟨u,tz,Small.all hN p (D := 1) (nu.mono fun _ h => h.le) small⟩
  rw [h,Submodule.mem_bot] at mem
  rw [mem,mem_sphere_zero_iff_norm,norm_zero] at hz
  exact zero_ne_one hz

end Blow

/-- No metric has positive tension. It is a consequence of the invariant
integration on a compact Kähler manifold. -/
def NoPos (N : Net Γ X W) (P : Pair Γ J) : Prop :=
  ∀ (H : N.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J), ¬∀ p, (tension H hH).1 p ∈ Pos J

/-- A form which is positive in the charts is positive. -/
theorem pos_of_charts {G : N.sect P.twist}
    (h : ∀ i, ∀ x ∈ closedBall (0 : W) 1, G.1 (N.c i x) ∈ Pos J) (p : X) : G.1 p ∈ Pos J := by
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  rw [G.2.2]; exact P.twist_pos g (h i x (ball_subset_closedBall hx))

/-- Solutions with small parameters stay at a bounded distance, if the
representation has no invariant subspaces and the bound is attained. -/
theorem Blow.absurd {𝒰 : Ultrafilter ℕ} {M : N.sect P.twist} (B : Blow 𝒰 M) [Nonempty N.ι]
    [Nontrivial E] (hN : N.Linked) (irr : P.Irred) (iso : ∀ v w, ⟪J v,J w⟫ = ⟪v,w⟫)
    (no : N.NoPos P) (Q : N.Force P) {t : ℕ → ℝ} (t0 : ∀ m, 0 < t m) (sol : ∀ m, Q.Sol (t m) (B.H m))
    (att : ∀ m, ∃ i, ∃ x ∈ closedBall (0 : W) 1, ∃ v : E, v ≠ 0 ∧
      ⟪op ((B.H m).1 (N.c i x)) v,v⟫ = Real.exp (B.l m)*⟪op (M.1 (N.c i x)) v,v⟫) : False := by
  let p : X := N.c (Classical.arbitrary N.ι) 0
  have bot : B.weak p = ⊥ := (irr (B.weak p) (fun g v hv => Blow.weak_act hN p g hv)
    fun v hv => Blow.weak_J iso p hv).resolve_right (Blow.weak_ne_top hN att p)
  have lg := Blow.large hN bot
  obtain ⟨C₁,C₁0,h₁⟩ := exists_low Q.posA
  set C₂ := N.nm P.twist 0 Q.B
  have C₂0 : 0 ≤ C₂ := apply_nonneg _ _
  obtain ⟨m,hm,hl⟩ := (lg.and (B.inf.eventually_gt_atTop (C₁*C₂))).exists
  refine no (B.H m) (B.pos m) (pos_of_charts fun i x hx w w0 => ?_)
  have hx2 : x ∈ closedBall (0 : W) 2 := closedBall_subset_closedBall (by norm_num) hx
  have e : op ((tension (B.H m) (B.pos m)).1 (N.c i x)) w =
      t m • (op (sand ((B.H m).1 (N.c i x)) (Q.A.1 (N.c i x))) w-op (Q.B.1 (N.c i x)) w) :=
    congrArg (fun s : N.sect P.twist => op (s.1 (N.c i x)) w)
      ((Force.sol_iff (B.pos m)).mp (sol m))
  rw [e,real_inner_smul_left,inner_sub_left,sand_form]
  refine mul_pos (t0 m) ?_
  have l1 := B.one m
  set l := B.l m
  set h := (B.H m).1 (N.c i x)
  have pw : 0 < ‖w‖ := norm_pos_iff.mpr w0
  have b₁ := hm i x hx w
  have b₂ : Real.exp (l/2)*‖w‖ ≤ ‖op h w‖ := by
    refine le_of_mul_le_mul_right ?_ pw
    calc _ = Real.exp (l/2)*‖w‖^2 := by ring
      _ ≤ _ := b₁
      _ ≤ _ := real_inner_le_norm _ _
  have b₃ : Real.exp l*‖w‖^2 ≤ ‖op h w‖^2 := by
    calc _ = (Real.exp (l/2)*‖w‖)^2 := by
          rw [mul_pow,← Real.exp_natCast_mul]; congr 2; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) b₂ 2
  have b₄ := h₁ i x hx2 (op h w)
  have b₅ : ⟪op (Q.B.1 (N.c i x)) w,w⟫ ≤ C₂*‖w‖^2 := by
    refine ((le_abs_self _).trans (form_le _ w)).trans ?_
    have : ‖Q.B.1 (N.c i x)‖ ≤ C₂ := (nm_spec Q.B 0 i).point hx2
    gcongr
  have b₆ : l ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
  have b₇ : C₁*(C₂*‖w‖^2) < C₁*⟪op (Q.A.1 (N.c i x)) (op h w),op h w⟫ := by
    calc _ = C₁*C₂*‖w‖^2 := by ring
      _ < l*‖w‖^2 := mul_lt_mul_of_pos_right hl (by positivity)
      _ ≤ Real.exp l*‖w‖^2 := by gcongr
      _ ≤ _ := b₃.trans b₄
  have := lt_of_mul_lt_mul_left b₇ C₁0.le
  linarith

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
