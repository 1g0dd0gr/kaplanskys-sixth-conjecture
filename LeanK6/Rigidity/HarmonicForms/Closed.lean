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

public import LeanK6.Rigidity.HarmonicForms.Curl
public import LeanK6.Rigidity.HarmonicForms.Box

@[expose] public section

set_option autoImplicit false

/-! §4.1. One-forms with values in a representation with a harmonic metric.
If the part of type (1,0) of the derivative of a form is closed, then it is
the derivative of the part of type (1,0) of an exact form. This is the
lemma on the two derivatives of a Kähler manifold, with coefficients. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Chart
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The curl of a one-form. -/
def tor (j : E →L[ℝ] E) (Q : W → W →L[ℝ] (E →L[ℝ] E)) (ξ : W → W →L[ℝ] E) (x v w : W) : E :=
  (fderiv ℝ ξ x (turn W v) w+Q x (turn W v) (ξ x w)-
    (fderiv ℝ ξ x (turn W w) v+Q x (turn W w) (ξ x v)))+j (fderiv ℝ ξ x v w-fderiv ℝ ξ x w v)

/-- The part of type (1,0) of a connection. -/
def bar (j : E →L[ℝ] E) (Q : W → W →L[ℝ] (E →L[ℝ] E)) (x : W) : W →L[ℝ] (E →L[ℝ] E) :=
  (-(1/2 : ℝ)) • (ContinuousLinearMap.compL ℝ E E E j).comp ((Q x).comp (turnL W))

variable {j : E →L[ℝ] E} {Q : W → W →L[ℝ] (E →L[ℝ] E)} {ξ ξ' : W → W →L[ℝ] E} {U : Set W} {x : W}

theorem bar_apply (v : W) (a : E) : bar j Q x v a = (-(1/2 : ℝ)) • j (Q x (turn W v) a) := rfl

theorem bar_smooth (sQ : ContDiffOn ℝ ∞ Q U) : ContDiffOn ℝ ∞ (bar j Q) U :=
  (contDiffOn_const.clm_comp (sQ.clm_comp contDiffOn_const)).const_smul (-(1/2 : ℝ))

theorem bar_deriv (oU : IsOpen U) (sQ : ContDiffOn ℝ ∞ Q U) (hx : x ∈ U) (v w : W) :
    fderiv ℝ (bar j Q) x v w = (-(1/2 : ℝ)) • j.comp (fderiv ℝ Q x v (turn W w)) := by
  let L : (W →L[ℝ] (E →L[ℝ] E)) →L[ℝ] (W →L[ℝ] (E →L[ℝ] E)) :=
    (-(1/2 : ℝ)) • ((ContinuousLinearMap.compL ℝ W (E →L[ℝ] E) (E →L[ℝ] E))
      (ContinuousLinearMap.compL ℝ E E E j)).comp
        ((ContinuousLinearMap.compL ℝ W W (E →L[ℝ] E)).flip (turnL W))
  exact congrArg (fun T : W →L[ℝ] W →L[ℝ] (E →L[ℝ] E) => T v w)
    (L.hasFDerivAt.comp x (has_at oU sQ hx)).fderiv

/-- The curl in terms of the part of type (1,0) of the derivative. -/
theorem tor_dol (jj : ∀ a, j (j a) = -a) (v w : W) :
    tor j Q ξ x v w = (2 : ℝ) • j (dol₁ j (bar j Q) ξ x v w) := by
  simp only [tor,dol₁,bar_apply,map_add,map_sub,map_smul,jj]
  module

theorem dol_of_tor (jj : ∀ a, j (j a) = -a) {v w : W} (h : tor j Q ξ x v w = 0) :
    dol₁ j (bar j Q) ξ x v w = 0 := by
  rw [tor_dol jj] at h
  have h' := (smul_eq_zero.mp h).resolve_left two_ne_zero
  have := jj (dol₁ j (bar j Q) ξ x v w)
  rw [h',map_zero] at this
  exact neg_eq_zero.mp this.symm

theorem tor_skew (v w : W) : tor j Q ξ x v w = -tor j Q ξ x w v := by
  simp only [tor,map_sub]; abel

theorem tor_add (v v' w : W) : tor j Q ξ x (v+v') w = tor j Q ξ x v w+tor j Q ξ x v' w := by
  simp only [tor,map_add,map_sub,add_apply]; abel
theorem tor_smul (r : ℝ) (v w : W) : tor j Q ξ x (r • v) w = r • tor j Q ξ x v w := by
  simp only [tor,map_smul,map_sub,smul_apply]; module
theorem tor_add' (v w w' : W) : tor j Q ξ x v (w+w') = tor j Q ξ x v w+tor j Q ξ x v w' := by
  rw [tor_skew,tor_add,tor_skew w,tor_skew w']; abel
theorem tor_smul' (r : ℝ) (v w : W) : tor j Q ξ x v (r • w) = r • tor j Q ξ x v w := by
  rw [tor_skew,tor_smul,tor_skew w,smul_neg,neg_neg]

theorem tor_sub (h : DifferentiableAt ℝ ξ x) (h' : DifferentiableAt ℝ ξ' x) (v w : W) :
    tor j Q (fun y => ξ y-ξ' y) x v w = tor j Q ξ x v w-tor j Q ξ' x v w := by
  rw [tor,tor,tor,fderiv_fun_sub h h']
  simp only [sub_apply,map_sub]; abel

/-- The second derivative of a holomorphic map and the imaginary unit. -/
theorem hess_swap {φ : W → W'} {y : W} (hφ : ContDiffAt ℂ ∞ φ y) (v w : W) :
    hess φ y (turn W v) w = hess φ y (turn W w) v := by
  have h₁ := hess_turn (hφ.of_le (by norm_num)) v (turn W w)
  have h₂ := hess_symm ((hφ.restrict_scalars ℝ).of_le (by norm_num)) v (turn W w)
  rw [← turn_apply,← turn_apply,turn_turn,map_neg,h₂] at h₁
  exact neg_injective h₁

/-- The curl under a holomorphic map. -/
theorem tor_change {ξ : W' → W' →L[ℝ] E} {Q : W' → W' →L[ℝ] (E →L[ℝ] E)} {ξ' : W → W →L[ℝ] E'}
    {Q' : W → W →L[ℝ] (E' →L[ℝ] E')} {j' : E' →L[ℝ] E'} {φ : W → W'} {y : W} {κ : E →L[ℝ] E'}
    (hφ : ContDiffAt ℂ ∞ φ y) (hξ : DifferentiableAt ℝ ξ (φ y))
    (e : ∀ᶠ z in 𝓝 y, ∀ w, ξ' z w = κ (ξ (φ z) (fderiv ℝ φ z w)))
    (eQ : ∀ w u, Q' y w (κ u) = κ (Q (φ y) (fderiv ℝ φ y w) u)) (ej : ∀ u, j' (κ u) = κ (j u))
    (v w : W) : tor j' Q' ξ' y v w = κ (tor j Q ξ (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)) := by
  have h₁ := hess_swap hφ v w
  have h₂ := hess_symm ((hφ.restrict_scalars ℝ).of_le (by norm_num)) w v
  have e0 := e.self_of_nhds
  rw [tor,tor,deriv_change hφ hξ e,deriv_change hφ hξ e,deriv_change hφ hξ e,
    deriv_change hφ hξ e,e0,e0,eQ,eQ,fderiv_turn hφ,fderiv_turn hφ,h₁,h₂]
  simp only [map_add,map_sub,ej]
  abel

/-- The derivative of the curl along a map which is constant to first order. -/
theorem tor_has (oU : IsOpen U) (sξ : ContDiffOn ℝ ∞ ξ U) (sQ : ContDiffOn ℝ ∞ Q U) (hx : x ∈ U)
    {r : W → W} (hr : HasFDerivAt r (0 : W →L[ℝ] W) x) (w : W) :
    ∃ L : W →L[ℝ] E, HasFDerivAt (fun y => tor j Q ξ y (r y) w) L x ∧ ∀ m, L m =
      (hess ξ x m (turn W (r x)) w+(fderiv ℝ Q x m (turn W (r x)) (ξ x w)+
          Q x (turn W (r x)) (fderiv ℝ ξ x m w))-
        (hess ξ x m (turn W w) (r x)+(fderiv ℝ Q x m (turn W w) (ξ x (r x))+
          Q x (turn W w) (fderiv ℝ ξ x m (r x)))))+j (hess ξ x m (r x) w-hess ξ x m w (r x)) := by
  have dd : HasFDerivAt (fderiv ℝ ξ) (hess ξ x) x := hess_deriv (at_two oU sξ hx)
  have db := has_at oU sξ hx
  have dQ := has_at oU sQ hx
  have t : HasFDerivAt (fun y => turnL W (r y)) (0 : W →L[ℝ] W) x :=
    ((turnL W).hasFDerivAt.comp x hr).congr_fderiv (ContinuousLinearMap.comp_zero _)
  have c : ∀ w : W, HasFDerivAt (fun _ : W => w) (0 : W →L[ℝ] W) x := fun w => hasFDerivAt_const w x
  refine ⟨_,((((dd.clm_apply t).clm_apply (c w)).add ((dQ.clm_apply t).clm_apply
    (db.clm_apply (c w)))).sub (((dd.clm_apply (c (turn W w))).clm_apply hr).add
      ((dQ.clm_apply (c (turn W w))).clm_apply (db.clm_apply hr)))).add
        (j.hasFDerivAt.comp x (((dd.clm_apply hr).clm_apply (c w)).sub
          ((dd.clm_apply (c w)).clm_apply hr))),fun m => ?_⟩
  simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,turnL_apply,zero_add]
  abel

theorem tor_smooth (oU : IsOpen U) (sξ : ContDiffOn ℝ ∞ ξ U) (sQ : ContDiffOn ℝ ∞ Q U)
    {r : W → W} (hr : ContDiffOn ℝ ∞ r U) (w : W) :
    ContDiffOn ℝ ∞ (fun y => tor j Q ξ y (r y) w) U := by
  have d : ContDiffOn ℝ ∞ (fderiv ℝ ξ) U := sξ.fderiv_of_isOpen oU (by simp)
  have t : ContDiffOn ℝ ∞ (fun y => turnL W (r y)) U := (turnL W).contDiff.comp_contDiffOn hr
  have c : ∀ w : W, ContDiffOn ℝ ∞ (fun _ : W => w) U := fun w => contDiffOn_const
  exact ((((d.clm_apply t).clm_apply (c w)).add ((sQ.clm_apply t).clm_apply
    (sξ.clm_apply (c w)))).sub (((d.clm_apply (c (turn W w))).clm_apply hr).add
      ((sQ.clm_apply (c (turn W w))).clm_apply (sξ.clm_apply hr)))).add
        (j.contDiff.comp_contDiffOn (((d.clm_apply hr).clm_apply (c w)).sub
          ((d.clm_apply (c w)).clm_apply hr)))
end Chart

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

/-- The part of type (1,1) vanishes in the charts when it vanishes at the centres. -/
theorem Field.lev_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ → V →L[ℝ] V}
    (F : K.Field σ) (h : ∀ p v w, lev (F.val p) 0 v w = 0) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v w : K.E) : lev (F.val p) x v w = 0 := by
  have h0 := centre_mem (K := K) (K.c p x)
  obtain ⟨φ,N,oN,xN,-,φx,sφ,-,eq,-⟩ := K.change (K.c p x) p 1 0 h0 x hx (by
    rw [K.centre,one_smul])
  rw [F.lev_law (p := K.c p x) (g := 1) hx
    (by filter_upwards [oN.mem_nhds xN] with z hz using sφ.contDiffAt (oN.mem_nhds hz))
    (by rw [φx]; exact h0) (by filter_upwards [oN.mem_nhds xN] with z hz using eq z hz),φx,h,
    map_zero]

/-- The difference of two one-forms with values in a representation. -/
def Field.sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ → V →L[ℝ] V}
    (F G : K.Field σ) : K.Field σ where
  val p x := F.val p x-G.val p x
  smooth p := (F.smooth p).sub (G.smooth p)
  law p q g y hy φ hφ hp e w := by
    rw [sub_apply,F.law p q g y hy φ hφ hp e,G.law p q g y hy φ hφ hp e,sub_apply,map_sub]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P) {j : E →L[ℝ] E}

open Form

/-- The part of type (1,0) of the connection of a harmonic metric is closed. -/
theorem Metric.bar_closed (hM : M.Flat) (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p))
    (v w : K.E) : fderiv ℝ (bar j (M.conn.val p)) x v w = fderiv ℝ (bar j (M.conn.val p)) x w v := by
  have l := M.conn.lev_zero (M.pluri hM) p hx v (turn K.E w)
  rw [lev,turn_turn,map_neg,neg_apply] at l
  rw [bar_deriv isOpen_ball (M.conn.smooth p) hx,bar_deriv isOpen_ball (M.conn.smooth p) hx,
    add_neg_eq_zero.mp l]

section Curl
variable (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) (ξ : K.Field fun g => P.ρ g)
include jρ

theorem Metric.tor_law {p q : X} {g : Γ} {y : K.E} (hy : y ∈ ball (0 : K.E) (K.r q))
    {φ : K.E → K.E} (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : K.E) (K.r p))
    (e : ∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) (v w : K.E) :
    tor j (M.conn.val q) (ξ.val q) y v w = P.ρ g (tor j (M.conn.val p) (ξ.val p) (φ y)
      (fderiv ℝ φ y v) (fderiv ℝ φ y w)) := by
  refine tor_change hφ.self_of_nhds (ξ.diff p hp) (ξ.near hy hφ hp e) (fun w u => ?_) (jρ g) v w
  rw [M.conn.law p q g y hy φ hφ hp e]
  change P.ρ g (_root_.id (M.conn.val p (φ y) (fderiv ℝ φ y w)) (P.ρ g⁻¹ (P.ρ g u))) = _
  rw [Net.rep_inv (ρ := P.ρ)]; rfl

/-- The curl vanishes in the charts when it vanishes at the centres. -/
theorem Metric.tor_zero (h : ∀ p v w, tor j (M.conn.val p) (ξ.val p) 0 v w = 0) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v w : K.E) : tor j (M.conn.val p) (ξ.val p) x v w = 0 := by
  have h0 := centre_mem (K := K) (K.c p x)
  obtain ⟨φ,N,oN,xN,-,φx,sφ,-,eq,-⟩ := K.change (K.c p x) p 1 0 h0 x hx (by
    rw [K.centre,one_smul])
  rw [M.tor_law jρ ξ (p := K.c p x) (g := 1) hx
    (by filter_upwards [oN.mem_nhds xN] with z hz using sφ.contDiffAt (oN.mem_nhds hz))
    (by rw [φx]; exact h0) (by filter_upwards [oN.mem_nhds xN] with z hz using eq z hz),φx,h,
    map_zero]
omit jρ

/-- The trace of the curl. -/
def Metric.rest (M : K.Metric P) (j : E →L[ℝ] E) (ξ : K.Field fun g => P.ρ g) (p : X) : E :=
  (1/2 : ℝ) • ∑ k, tor j (M.conn.val p) (ξ.val p) 0 (bas K.E k) (turn K.E (bas K.E k))

/-- The curl as a bilinear map, with one argument rotated. -/
def torL {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (j : E →L[ℝ] E) (Q : W → W →L[ℝ] (E →L[ℝ] E)) (ξ : W → W →L[ℝ] E) (x : W) :
    W →ₗ[ℝ] W →ₗ[ℝ] E := LinearMap.mk₂ ℝ (fun v w => tor j Q ξ x v (turn W w))
  (fun v v' w => tor_add v v' _) (fun r v w => tor_smul r v _)
  (fun v w w' => by rw [map_add,tor_add']) fun r v w => by rw [map_smul,tor_smul']

include jρ
theorem Metric.rest_move (p : X) (g : Γ) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    M.rest j ξ (g • K.c p x) = P.ρ g ((1/2 : ℝ) • ∑ k, tor j (M.conn.val p) (ξ.val p) x
      (re (K.a p x) (bas K.E k)) (turn K.E (bas K.E k))) := by
  set q := g • K.c p x with hq
  have h0 := centre_mem (K := K) q
  obtain ⟨φ,N,oN,yN,-,φy,sφ,mφ,eq,law⟩ := K.change p q g x hx 0 h0 (K.centre q)
  have hφ : ContDiffAt ℂ ∞ φ 0 := sφ.contDiffAt (oN.mem_nhds yN)
  have l := law 0 yN
  rw [φy] at l
  have t := trace_law (b := torL j (M.conn.val q) (ξ.val q) 0)
    (b' := (torL j (M.conn.val p) (ξ.val p) x).compr₂ (P.ρ g).toLinearMap)
    (K.symm q 0 h0) (K.semidef q h0) hφ l fun v w => by
      change tor j (M.conn.val q) (ξ.val q) 0 v (turn K.E w) = P.ρ g (tor j (M.conn.val p) (ξ.val p) x
        (fderiv ℝ φ 0 v) (turn K.E (fderiv ℝ φ 0 w)))
      rw [M.tor_law jρ ξ (p := p) (g := g) h0
        (by filter_upwards [oN.mem_nhds yN] with z hz using sφ.contDiffAt (oN.mem_nhds hz))
        (by rw [φy]; exact hx) (by filter_upwards [oN.mem_nhds yN] with z hz using eq z hz),φy,
        fderiv_turn hφ]
  rw [K.one] at t
  rw [Metric.rest,map_smul,map_sum]
  exact congrArg _ t

theorem Metric.rest_at (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    M.rest j ξ (K.c p x) = (1/2 : ℝ) • ∑ k, tor j (M.conn.val p) (ξ.val p) x
      (re (K.a p x) (bas K.E k)) (turn K.E (bas K.E k)) := by
  have h := M.rest_move jρ ξ p 1 hx
  rwa [one_smul,map_one] at h

theorem Metric.rest_equiv (g : Γ) (p : X) : M.rest j ξ (g • p) = P.ρ g (M.rest j ξ p) := by
  have h := M.rest_move jρ ξ p g (centre_mem p)
  rwa [← M.rest_at jρ ξ p (centre_mem p),K.centre] at h

theorem Metric.rest_smooth : K.Smooth (M.rest j ξ) := fun p => by
  have h : ContDiffOn ℝ ∞ (fun x => (1/2 : ℝ) • ∑ k, tor j (M.conn.val p) (ξ.val p) x
      (re (K.a p x) (bas K.E k)) (turn K.E (bas K.E k))) (ball 0 (K.r p)) :=
    (ContDiffOn.sum fun k _ => tor_smooth isOpen_ball (ξ.smooth p) (M.conn.smooth p)
      (K.vec_smooth p _) _).const_smul (1/2 : ℝ)
  exact h.congr fun x hx => M.rest_at jρ ξ p hx
end Curl

end ClosedHermitianForm
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
