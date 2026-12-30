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

public import LeanK6.Rigidity.HarmonicForms.Sampson
public import LeanK6.Rigidity.HarmonicForms.Existence

@[expose] public section

set_option autoImplicit false

/-! §4.1. Existence of harmonic metrics for irreducible representations of
a group acting properly and cocompactly on a connected Kähler manifold.
The tension of a metric is the trace of the derivative of its logarithmic
derivative. In particular, the tension cannot be positive at every
point of the manifold. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J}

open Form Net

/-- The metric of an equivariant section of the net. -/
def Metric.ofSect (s : K.Scale) (H : s.net.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J) : K.Metric P where
  H := H.1
  smooth := (s.mem_sect.mp H.2).1
  pos := hH
  equiv := H.2.2

/-- The second derivatives of a metric, corrected by the first ones. -/
def Metric.bend (M : K.Metric P) (p : X) (v : K.E) : Form J :=
  hess (M.chart p) 0 v v-
    blend (fderiv ℝ (M.chart p) 0 v) (inv (M.chart p 0)) (fderiv ℝ (M.chart p) 0 v)

theorem Metric.flat_bend (M : K.Metric P) (p : X) :
    M.conn.flat p = op (inv (M.chart p 0))*op (∑ k, M.bend p (bas K.E k)) := by
  have d : ∀ v w, fderiv ℝ (logd (M.chart p)) 0 v w = _ := fun v w =>
    logd_deriv (h := M.chart p) isOpen_ball (M.smooth p) (fun _ _ => M.pos _) (centre_mem p) v w
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change fderiv ℝ (logd (M.chart p)) 0 (bas K.E k) (bas K.E k) = _
  rw [d]
  refine ContinuousLinearMap.ext fun v => ?_
  set R := inv (M.chart p 0)
  set D := fderiv ℝ (M.chart p) 0 (bas K.E k)
  change op R (op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) v)-op R (op D (op R (op D v))) =
    op R (op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) v-
      (1/2 : ℝ) • (op D (op R (op D v))+op D (op R (op D v))))
  rw [← map_sub]; congr 2; module

variable (s : K.Scale)

/-- The Laplace operator at the centre of a normal chart. -/
theorem lap_centre {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : X → V}
    (hu : K.Smooth u) (p : X) :
    s.net.lap u p = ∑ k, hess (fun x => u (K.c p x)) 0 (bas K.E k) (bas K.E k) := by
  have h := s.lap_normal hu p (centre_mem p)
  rw [K.centre,lapl,K.one] at h
  exact h

theorem tension_flat (H : s.net.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J) (p : X) :
    (Metric.ofSect s H hH).conn.flat p = op (inv (H.1 p))*op ((tension H hH).1 p) := by
  set M := Metric.ofSect s H hH with hM
  have c0 : M.chart p 0 = H.1 p := congrArg H.1 (K.centre p)
  rw [M.flat_bend,c0]
  congr 2
  have smI : K.Smooth (invS H hH).1 := (s.mem_sect.mp (invS H hH).2).1
  refine ext_form fun v => ?_
  have l₁ : (s.net.Lap _ H).1 p = _ := lap_centre s M.smooth p
  have l₂ : (s.net.Lap _ (invS H hH)).1 p = _ := lap_centre s smI p
  change _ = ⟪(1/2 : ℝ) • (op ((s.net.Lap _ H).1 p) v-op (H.1 p)
    (op ((s.net.Lap _ (invS H hH)).1 p) (op (H.1 p) v))),v⟫
  rw [real_inner_smul_left,inner_sub_left,sa (H.1 _),l₁,l₂]
  have sf : ∀ (f : Fin (finrank ℝ K.E) → Form J) (u w : E),
      ⟪op (∑ k, f k) u,w⟫ = ∑ k, ⟪op (f k) u,w⟫ := fun f u w => by
    rw [map_sum,sum_apply,sum_inner]
  rw [sf,sf,sf,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have t₁ := twice_line (at_two isOpen_ball (M.smooth p) (centre_mem p)) (bas K.E k)
  have t₂ := twice_line (at_two isOpen_ball (smI p) (centre_mem p)) (bas K.E k)
  have e := (twice_inverse t₁ t₂ (Eventually.of_forall fun t v => Pos.left (hH _) v) v).2
  simp only [zero_smul,add_zero] at e
  have i0 : (invS H hH).1 (K.c p 0) = inv (H.1 p) := congrArg (fun q => inv (H.1 q)) (K.centre p)
  rw [i0] at e
  have h0 : M.H (K.c p 0) = H.1 p := c0
  rw [h0] at e
  have b : ⟪op (M.bend p (bas K.E k)) v,v⟫ = ⟪op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) v,v⟫-
      ⟪op (inv (H.1 p)) (op (fderiv ℝ (M.chart p) 0 (bas K.E k)) v),
        op (fderiv ℝ (M.chart p) 0 (bas K.E k)) v⟫ := by
    rw [Metric.bend,op_sub,inner_sub_left,blend_form,c0]
  rw [b]
  change _+_ = 2*⟪op (inv (H.1 p)) (op (fderiv ℝ (M.chart p) 0 (bas K.E k)) v),
        op (fderiv ℝ (M.chart p) 0 (bas K.E k)) v⟫ at e
  change _ = 1/2*(⟪op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) v,v⟫-_)
  change ⟪op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) v,v⟫+_ = _ at e
  linarith

/-- No metric has positive tension. -/
theorem no_pos [Nonempty X] [Nontrivial E] : s.net.NoPos P := by
  intro H hH pos
  let M := Metric.ofSect s H hH
  have d : ∀ p, M.logdet.div p = trL E (op ((tension H hH).1 p)*op (inv (H.1 p))) := fun p => by
    rw [M.logdet_div,tension_flat,trL_comm]
  have pp : ∀ p, 0 < M.logdet.div p := fun p => by
    rw [d]; exact trace_pos (Pos.inv_mem (hH p)) (pos p)
  obtain ⟨p⟩ := ‹Nonempty X›
  exact (pp p).ne' (M.logdet.vanish (fun p => (pp p).le) p)

/-- Existence of a harmonic metric for an irreducible representation. -/
theorem exists_metric [Nonempty X] [Nontrivial E] (irr : P.Irred)
    (iso : ∀ v w, ⟪J v,J w⟫ = ⟪v,w⟫) : ∃ M : K.Metric P, M.Flat := by
  obtain ⟨s⟩ := K.exists_scale
  have : Nonempty s.net.ι := by
    obtain ⟨p⟩ := ‹Nonempty X›
    obtain ⟨-,i,-⟩ := s.net.cover p
    exact ⟨i⟩
  obtain ⟨H,hH,t⟩ := exists_harmonic (resolvent s.solver P.twist) s.linked irr iso (no_pos s)
    (no_pos s)
  refine ⟨Metric.ofSect s H hH,fun p => ?_⟩
  rw [tension_flat,t]
  refine ContinuousLinearMap.ext fun v => ?_
  exact map_zero (op (inv (H.1 p)))

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
