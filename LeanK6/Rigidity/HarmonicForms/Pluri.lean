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

public import LeanK6.Rigidity.HarmonicForms.Natural

@[expose] public section

set_option autoImplicit false

/-! §4.1. Equivariant metrics on a Kähler manifold with a proper cocompact
action. The logarithm of the determinant excludes metrics with positive
tension, and harmonic metrics are pluriharmonic. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Traces
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

/-- The trace of a product with an operator with a frame. -/
theorem trace_frame {κ : Type*} [Fintype κ] {R : E →L[ℝ] E} {ξ : κ → E} (h : Frame R ξ)
    (A : E →L[ℝ] E) : trL E (A*R) = ∑ k, ⟪A (ξ k),ξ k⟫ := by
  have e : A*R = ∑ k, (innerSL ℝ (ξ k)).smulRight (A (ξ k)) := by
    ext v
    rw [sum_apply]
    change A (R v) = ∑ k, ⟪ξ k,v⟫ • A (ξ k)
    rw [← h v,map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  rw [e,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trL_rank]
  exact real_inner_comm _ _

theorem Pos.frame {R : Form J} (hR : R ∈ Pos J) :
    ∃ ξ : Fin (finrank ℝ E) → E, Frame (op R) ξ :=
  exists_frame (fun v w => sa R v w) (Pos.nonneg hR)

/-- The trace of a product of two metrics is positive. -/
theorem trace_pos [Nontrivial E] {R S : Form J} (hR : R ∈ Pos J) (hS : S ∈ Pos J) :
    0 < trL E (op S*op R) := by
  obtain ⟨ξ,hξ⟩ := Pos.frame hR
  rw [trace_frame hξ]
  have ex : ∃ k, ξ k ≠ 0 := by
    by_contra no
    push Not at no
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    have := hξ v
    simp_rw [no,smul_zero,Finset.sum_const_zero] at this
    have p := hR v hv
    rw [← this,inner_zero_left] at p
    exact lt_irrefl _ p
  obtain ⟨k,hk⟩ := ex
  exact Finset.sum_pos' (fun k _ => Pos.nonneg hS _) ⟨k,Finset.mem_univ k,hS _ hk⟩

/-- The operators which are self-adjoint for a metric. -/
def SA (G : Form J) (T : E →L[ℝ] E) : Prop := ∀ v w, ⟪op G (T v),w⟫ = ⟪op G v,T w⟫

/-- The operators which are skew-adjoint for a metric. -/
def SK (G : Form J) (T : E →L[ℝ] E) : Prop := ∀ v w, ⟪op G (T v),w⟫ = -⟪op G v,T w⟫

variable {G : Form J}

theorem SA.add {S T : E →L[ℝ] E} (hS : SA G S) (hT : SA G T) : SA G (S+T) := fun v w => by
  rw [add_apply,add_apply,map_add,inner_add_left,inner_add_right,hS,hT]

theorem SA.smul {T : E →L[ℝ] E} (r : ℝ) (hT : SA G T) : SA G (r • T) := fun v w => by
  rw [smul_apply,smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right,hT]

theorem SK.sub {S T : E →L[ℝ] E} (hS : SK G S) (hT : SK G T) : SK G (S-T) := fun v w => by
  rw [sub_apply,sub_apply,map_sub,inner_sub_left,inner_sub_right,hS,hT]; ring

theorem SK.smul {T : E →L[ℝ] E} (r : ℝ) (hT : SK G T) : SK G (r • T) := fun v w => by
  rw [smul_apply,smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right,hT]; ring

theorem SA.comm {S T : E →L[ℝ] E} (hS : SA G S) (hT : SA G T) : SK G (S*T-T*S) := fun v w => by
  rw [sub_apply,sub_apply,map_sub,inner_sub_left,inner_sub_right]
  change ⟪op G (S (T v)),w⟫-⟪op G (T (S v)),w⟫ = -(⟪op G v,S (T w)⟫-⟪op G v,T (S w)⟫)
  rw [hS,hT,hT,hS]; ring

theorem SA.anti {S T : E →L[ℝ] E} (hS : SA G S) (hT : SA G T) : SA G (S*T+T*S) := fun v w => by
  rw [add_apply,add_apply,map_add,inner_add_left,inner_add_right]
  change ⟪op G (S (T v)),w⟫+⟪op G (T (S v)),w⟫ = ⟪op G v,S (T w)⟫+⟪op G v,T (S w)⟫
  rw [hS,hT,hT,hS]; ring

theorem sa_of (hG : G ∈ Pos J) (S : Form J) : SA G (op (inv G)*op S) := fun v w => by
  change ⟪op G (op (inv G) (op S v)),w⟫ = ⟪op G v,op (inv G) (op S w)⟫
  rw [Pos.right hG,sa G,Pos.right hG,sa S]

theorem square_frame (hG : G ∈ Pos J) (T : E →L[ℝ] E) {ξ : Fin (finrank ℝ E) → E}
    (h : Frame (op (inv G)) ξ) : trL E (T*T) = ∑ k, ⟪op G (T (T (ξ k))),ξ k⟫ := by
  have e : T*T = (T*T*op (inv G))*op G := by
    rw [mul_assoc (T*T)]
    have : op (inv G)*op G = 1 := ContinuousLinearMap.ext fun v => Pos.left hG v
    rw [this,mul_one]
  rw [e,trL_comm,← mul_assoc,trace_frame h]; rfl

theorem frame_kill (hG : G ∈ Pos J) {T : E →L[ℝ] E} {ξ : Fin (finrank ℝ E) → E}
    (h : Frame (op (inv G)) ξ) (z : ∀ k, T (ξ k) = 0) : T = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have := h (op G v)
  rw [Pos.left hG] at this
  rw [← this,map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul,z,smul_zero]

/-- The square of a self-adjoint operator. -/
theorem SA.square (hG : G ∈ Pos J) {T : E →L[ℝ] E} (h : SA G T) :
    0 ≤ trL E (T*T) ∧ (trL E (T*T) = 0 → T = 0) := by
  obtain ⟨ξ,hξ⟩ := Pos.frame (Pos.inv_mem hG)
  have e : trL E (T*T) = ∑ k, ⟪op G (T (ξ k)),T (ξ k)⟫ := by
    rw [square_frame hG T hξ]
    exact Finset.sum_congr rfl fun k _ => h _ _
  have nn : ∀ k, 0 ≤ ⟪op G (T (ξ k)),T (ξ k)⟫ := fun k => Pos.nonneg hG _
  rw [e]
  refine ⟨Finset.sum_nonneg fun k _ => nn k,fun z => frame_kill hG hξ fun k => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nn k).mp z k (Finset.mem_univ k)
  by_contra nz
  exact (hG _ nz).ne' this

/-- The square of a skew-adjoint operator. -/
theorem SK.square (hG : G ∈ Pos J) {T : E →L[ℝ] E} (h : SK G T) :
    trL E (T*T) ≤ 0 ∧ (trL E (T*T) = 0 → T = 0) := by
  obtain ⟨ξ,hξ⟩ := Pos.frame (Pos.inv_mem hG)
  have e : trL E (T*T) = -∑ k, ⟪op G (T (ξ k)),T (ξ k)⟫ := by
    rw [square_frame hG T hξ,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => h _ _
  have nn : ∀ k, 0 ≤ ⟪op G (T (ξ k)),T (ξ k)⟫ := fun k => Pos.nonneg hG _
  rw [e]
  refine ⟨neg_nonpos.mpr (Finset.sum_nonneg fun k _ => nn k),fun z => frame_kill hG hξ fun k => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nn k).mp (neg_eq_zero.mp z) k
    (Finset.mem_univ k)
  by_contra nz
  exact (hG _ nz).ne' this
end Traces

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

/-- A smooth equivariant metric. -/
structure Metric (P : Pair Γ J) where
  H : X → Form J
  smooth : K.Smooth H
  pos : ∀ p, H p ∈ Pos J
  equiv : ∀ g p, H (g • p) = P.twist g (H p)

variable {K} {P : Pair Γ J}

/-- Conjugation by an element of the group. -/
def conj (P : Pair Γ J) (g : Γ) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (P.ρ g) (P.ρ g⁻¹)

theorem conj_apply (g : Γ) (A : E →L[ℝ] E) : conj P g A = P.ρ g*A*P.ρ g⁻¹ := rfl

theorem rho_inv (g : Γ) : P.ρ g⁻¹*P.ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
theorem rho_inv' (g : Γ) : P.ρ g*P.ρ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
theorem rho'_inv (g : Γ) : P.ρ' g⁻¹*P.ρ' g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]

theorem conj_one (A : E →L[ℝ] E) : conj P 1 A = A := by
  rw [conj_apply,inv_one,map_one,one_mul,mul_one]

theorem conj_mul (g : Γ) (A B : E →L[ℝ] E) : conj P g (A*B) = conj P g A*conj P g B := by
  rw [conj_apply,conj_apply,conj_apply]
  calc P.ρ g*(A*B)*P.ρ g⁻¹ = P.ρ g*A*1*(B*P.ρ g⁻¹) := by rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← rho_inv (P := P) g]; simp only [mul_assoc]

theorem trace_conj (g : Γ) (A : E →L[ℝ] E) : trL E (conj P g A) = trL E A := by
  rw [conj_apply,trL_comm,← mul_assoc,rho_inv,one_mul]

/-- The metric in a normal chart. -/
def Metric.chart (M : K.Metric P) (p : X) (x : K.E) : Form J := M.H (K.c p x)

/-- The logarithmic derivative of a metric. -/
def Metric.conn (M : K.Metric P) : K.Field (conj P) where
  val p := logd (M.chart p)
  smooth p := logd_smooth isOpen_ball (M.smooth p) fun x _ => M.pos _
  law p q g y hy φ hφ hp e w := by
    have e' : M.chart q =ᶠ[𝓝 y] fun z => P.twist g (M.chart p (φ z)) := by
      filter_upwards [e] with z hz
      rw [Metric.chart,hz,M.equiv]; rfl
    have d₁ : HasFDerivAt (M.chart p) (fderiv ℝ (M.chart p) (φ y)) (φ y) :=
      ((M.smooth.at p hp).differentiableAt (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt φ (fderiv ℝ φ y) y :=
      ((hφ.self_of_nhds.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    have d₃ := (P.twist g).hasFDerivAt.comp y (d₁.comp y d₂)
    have d : fderiv ℝ (M.chart q) y w = P.twist g (fderiv ℝ (M.chart p) (φ y) (fderiv ℝ φ y w)) := by
      rw [e'.fderiv_eq]
      exact congrArg (fun T : K.E →L[ℝ] Form J => T w) d₃.fderiv
    have i : inv (M.chart q y) = P.flip.twist g (inv (M.chart p (φ y))) := by
      rw [e'.self_of_nhds]; exact (P.twist_inv g (M.pos _)).symm
    rw [logd_apply,logd_apply,d,i]
    refine ContinuousLinearMap.ext fun v => ?_
    change op (P.flip.twist g (inv (M.chart p (φ y)))) (op (P.twist g _) v) = P.ρ g _
    rw [P.twist_apply,P.flip.twist_apply]
    change P.ρ g (op _ (P.ρ' g⁻¹ (P.ρ' g _))) = _
    rw [Net.rep_inv (ρ := P.ρ')]; rfl

/-- The metric is harmonic. -/
def Metric.Flat (M : K.Metric P) : Prop := ∀ p, M.conn.flat p = 0

theorem centre_mem (p : X) : (0 : K.E) ∈ ball 0 (K.r p) := mem_ball_self (K.pos p)

theorem Metric.sa (M : K.Metric P) (p : X) (x v : K.E) : SA (M.chart p x) (M.conn.val p x v) :=
  sa_of (M.pos _) _

/-- The one-form `d log det` of a metric. -/
def Metric.logdet (M : K.Metric P) : K.OneForm := OneForm.of
  (fun p x => ((trL E).comp (M.conn.val p x)).toLinearMap)
  (fun p v => (trL E).contDiff.comp_contDiffOn ((M.conn.smooth p).clm_apply contDiffOn_const))
  (fun p q g y hy φ hφ hp e w => by
    change trL E (M.conn.val q y w) = trL E (M.conn.val p (φ y) (fderiv ℝ φ y w))
    rw [M.conn.law p q g y hy φ hφ hp e,trace_conj])

theorem Metric.logdet_div (M : K.Metric P) (p : X) : M.logdet.div p = trL E (M.conn.flat p) := by
  have d : HasFDerivAt (M.conn.val p) (fderiv ℝ (M.conn.val p) 0) 0 :=
    (M.conn.diff p (centre_mem p)).hasFDerivAt
  have each : ∀ k, HasFDerivAt (fun x => trL E (M.conn.val p x (bas K.E k))) ((trL E).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (bas K.E k)).comp
        (fderiv ℝ (M.conn.val p) 0))) 0 := fun k =>
    (trL E).hasFDerivAt.comp (0 : K.E)
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (bas K.E k)).hasFDerivAt.comp (0 : K.E) d)
  refine (OneForm.of_div each).trans ?_
  rw [Field.flat,map_sum]
  rfl
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
