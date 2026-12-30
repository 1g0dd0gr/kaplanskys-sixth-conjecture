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

public import LeanK6.Rigidity.HarmonicForms.Dol

@[expose] public section

set_option autoImplicit false

/-! §4.1. The curl of a one-form with values in a representation with a
harmonic metric. It is the sum of the conjugate derivative of the form and
of its derivative multiplied by the imaginary unit. When the curl is closed
and has no trace, it is the divergence of a one-form up to a square, and
therefore it vanishes. This file contains the identities at the centre of
a normal chart. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Jets
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of a one-form and of a connection at a point. -/
structure CurlJet (W E : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  j : E →L[ℝ] E
  Q : W →ₗ[ℝ] (E →L[ℝ] E)
  D : W →ₗ[ℝ] W →ₗ[ℝ] (E →L[ℝ] E)
  b : W →ₗ[ℝ] E
  Db : W →ₗ[ℝ] W →ₗ[ℝ] E
  D2b : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] E
  symm : ∀ m v w, D2b m v w = D2b v m w
  comm : ∀ v a, j (Q v a) = Q v (j a)
  curl : ∀ v w, D v w-D w v = Q w*Q v-Q v*Q w
  pluri : ∀ v w, D v w+D (turn W w) (turn W v) = 0

namespace CurlJet
variable (s : CurlJet W E)

/-- The curl. -/
def T (v w : W) : E := (s.Db (turn W v) w+s.Q (turn W v) (s.b w)-
  (s.Db (turn W w) v+s.Q (turn W w) (s.b v)))+s.j (s.Db v w-s.Db w v)

/-- The derivative of the curl. -/
def T' (m v w : W) : E := (s.D2b m (turn W v) w+(s.D m (turn W v) (s.b w)+s.Q (turn W v) (s.Db m w))-
  (s.D2b m (turn W w) v+(s.D m (turn W w) (s.b v)+s.Q (turn W w) (s.Db m v))))+
    s.j (s.D2b m v w-s.D2b m w v)

theorem T_skew (v w : W) : s.T v w = -s.T w v := by
  simp only [T,map_sub]; abel

theorem T'_skew (m v w : W) : s.T' m v w = -s.T' m w v := by
  simp only [T',map_sub]; abel

theorem T_add (v v' w : W) : s.T (v+v') w = s.T v w+s.T v' w := by
  simp only [T,map_add,map_sub,LinearMap.add_apply,add_apply]; abel
theorem T_smul (r : ℝ) (v w : W) : s.T (r • v) w = r • s.T v w := by
  simp only [T,map_smul,map_sub,LinearMap.smul_apply,smul_apply]; module
theorem T_add' (v w w' : W) : s.T v (w+w') = s.T v w+s.T v w' := by
  rw [T_skew,T_add,T_skew s w,T_skew s w']; abel
theorem T_smul' (r : ℝ) (v w : W) : s.T v (r • w) = r • s.T v w := by
  rw [T_skew,T_smul,T_skew s w,smul_neg,neg_neg]

theorem T'_add₀ (m m' v w : W) : s.T' (m+m') v w = s.T' m v w+s.T' m' v w := by
  simp only [T',map_add,map_sub,LinearMap.add_apply,add_apply]; abel
theorem T'_smul₀ (r : ℝ) (m v w : W) : s.T' (r • m) v w = r • s.T' m v w := by
  simp only [T',map_smul,map_sub,LinearMap.smul_apply,smul_apply]; module
theorem T'_add (m v v' w : W) : s.T' m (v+v') w = s.T' m v w+s.T' m v' w := by
  simp only [T',map_add,map_sub,LinearMap.add_apply,add_apply]; abel
theorem T'_smul (r : ℝ) (m v w : W) : s.T' m (r • v) w = r • s.T' m v w := by
  simp only [T',map_smul,map_sub,LinearMap.smul_apply,smul_apply]; module
theorem T'_add' (m v w w' : W) : s.T' m v (w+w') = s.T' m v w+s.T' m v w' := by
  rw [T'_skew,T'_add,T'_skew s m w,T'_skew s m w']; abel
theorem T'_smul' (r : ℝ) (m v w : W) : s.T' m v (r • w) = r • s.T' m v w := by
  rw [T'_skew,T'_smul,T'_skew s m w,smul_neg,neg_neg]

variable (cl : ∀ u v w, s.T' u v w+s.T' v w u+s.T' w u v = 0)

theorem curl_apply (v w : W) (a : E) : s.D v w a = s.D w v a+(s.Q w (s.Q v a)-s.Q v (s.Q w a)) := by
  have := congrArg (fun T : E →L[ℝ] E => T a) (s.curl v w)
  change s.D v w a-s.D w v a = s.Q w (s.Q v a)-s.Q v (s.Q w a) at this
  rw [← this]; abel

theorem pluri_apply (v w : W) (a : E) : s.D v (turn W w) a = s.D w (turn W v) a := by
  have := congrArg (fun T : E →L[ℝ] E => T a) (s.pluri v (turn W w))
  change s.D v (turn W w) a+s.D (turn W (turn W w)) (turn W v) a = 0 at this
  rw [turn_turn,map_neg,LinearMap.neg_apply,neg_apply] at this
  exact add_neg_eq_zero.mp this

include cl in
/-- A closed curl is closed for the conjugate derivative. -/
theorem conj_closed (u v w : W) : (s.T' (turn W u) v w+s.Q (turn W u) (s.T v w))+
    (s.T' (turn W v) w u+s.Q (turn W v) (s.T w u))+
      (s.T' (turn W w) u v+s.Q (turn W w) (s.T u v)) = 0 := by
  have h := congrArg s.j (cl u v w)
  rw [map_zero] at h
  rw [← neg_zero,← h]
  simp only [T,T',map_add,map_sub,s.comm]
  rw [s.curl_apply (turn W u) (turn W v),s.curl_apply (turn W v) (turn W w),
    s.curl_apply (turn W w) (turn W u),s.pluri_apply u v,s.pluri_apply v w,s.pluri_apply w u,
    s.symm (turn W u) v,s.symm (turn W u) w,s.symm (turn W v) w,s.symm (turn W v) u,
    s.symm (turn W w) u,s.symm (turn W w) v,s.symm (turn W u) (turn W v),
    s.symm (turn W v) (turn W w),s.symm (turn W w) (turn W u),s.symm u v,s.symm v w,s.symm w u]
  abel

variable (tr : ∑ k, s.T (bas W k) (turn W (bas W k)) = 0)
  (tr' : ∀ m, ∑ k, s.T' m (bas W k) (turn W (bas W k)) = 0)

theorem halve {V : Type*} [AddCommGroup V] [Module ℝ V] {a : V} (h : a+a = 0) : a = 0 := by
  rw [← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

include cl tr' in
/-- The rotated divergence of a closed curl without trace. -/
theorem div_turn (w : W) : ∑ k, s.T' (bas W k) (turn W (bas W k)) w = 0 := by
  have r := rot_one (W := W) (fun x y => s.T' x w y) (fun x y z => s.T'_add₀ x y w z)
    (fun r x z => s.T'_smul₀ r x w z) (fun z x y => s.T'_add' z w x y)
    (fun r z x => s.T'_smul' r z w x)
  have e : ∑ k, s.T' (turn W (bas W k)) w (bas W k) =
      ∑ k, s.T' (bas W k) (turn W (bas W k)) w := by
    rw [r,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => (s.T'_skew _ _ _).symm
  have t := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) =>
    cl (bas W k) (turn W (bas W k)) w
  rw [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_add_distrib,tr',e,add_zero] at t
  exact halve t

include cl tr tr' in
/-- The divergence of a closed curl without trace. -/
theorem div_zero (w : W) :
    ∑ k, (s.T' (bas W k) (bas W k) w+s.Q (bas W k) (s.T (bas W k) w)) = 0 := by
  let G : W → W → W → E := fun u v w => s.T' u v w+s.Q u (s.T v w)
  have r := rot (W := W) (fun x y => G x y w)
    (fun x y z => by simp only [G,s.T'_add₀,map_add,add_apply]; abel)
    (fun r x z => by simp only [G,s.T'_smul₀,map_smul,smul_apply]; module)
    (fun z x y => by simp only [G,s.T'_add,s.T_add,map_add]; abel)
    (fun r z x => by simp only [G,s.T'_smul,s.T_smul,map_smul]; module)
  have t := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) =>
    s.conj_closed cl (bas W k) (turn W (bas W k)) w
  have a₁ : ∑ k, (s.T' (turn W (turn W (bas W k))) w (bas W k)+
      s.Q (turn W (turn W (bas W k))) (s.T w (bas W k))) = ∑ k, G (bas W k) (bas W k) w :=
    Finset.sum_congr rfl fun k _ => by
      have n₁ := s.T'_smul₀ (-1) (bas W k) w (bas W k)
      rw [neg_one_smul,neg_one_smul] at n₁
      rw [turn_turn,n₁,s.T'_skew,neg_neg,map_neg,neg_apply,s.T_skew w,map_neg,neg_neg]
  have a₂ : ∑ k, (s.T' (turn W w) (bas W k) (turn W (bas W k))+
      s.Q (turn W w) (s.T (bas W k) (turn W (bas W k)))) = 0 := by
    rw [Finset.sum_add_distrib,tr',← map_sum,tr,map_zero,add_zero]
  rw [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_add_distrib,a₁,a₂,add_zero] at t
  change ∑ k, G (turn W (bas W k)) (turn W (bas W k)) w+∑ k, G (bas W k) (bas W k) w = 0 at t
  rw [r] at t
  exact halve t

variable (h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hQ : ∀ u v w, h (s.Q u v) w = h v (s.Q u w))
include cl tr tr' hQ in
/-- The divergence of the one-form built from the curl is half of its square. -/
theorem square : ∑ k, ∑ l,
    ((h (s.T' (bas W k) (bas W k) (bas W l)+s.Q (bas W k) (s.T (bas W k) (bas W l)))
        (s.j (s.b (bas W l)))+h (s.T (bas W k) (bas W l)) (s.j (s.Db (bas W k) (bas W l))))-
      (h (s.T' (bas W k) (turn W (bas W k)) (bas W l)+
          s.Q (bas W k) (s.T (turn W (bas W k)) (bas W l))) (s.b (bas W l))+
        h (s.T (turn W (bas W k)) (bas W l)) (s.Db (bas W k) (bas W l)))) =
    (1/2 : ℝ)*∑ k, ∑ l, h (s.T (bas W k) (bas W l)) (s.T (bas W k) (bas W l)) := by
  have z₁ : ∑ k, ∑ l, h (s.T' (bas W k) (bas W k) (bas W l)+
      s.Q (bas W k) (s.T (bas W k) (bas W l))) (s.j (s.b (bas W l))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← LinearMap.sum_apply,← map_sum,s.div_zero cl tr tr',map_zero,LinearMap.zero_apply]
  have z₂ : ∑ k, ∑ l, h (s.T' (bas W k) (turn W (bas W k)) (bas W l)) (s.b (bas W l)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← LinearMap.sum_apply,← map_sum,s.div_turn cl tr',map_zero,LinearMap.zero_apply]
  -- the covariant derivative of the form
  let Y : W → W → E := fun v w => s.Db v w+s.Q v (s.b w)
  have r₁ : ∑ k, ∑ l, h (s.T (turn W (bas W k)) (bas W l)) (Y (bas W k) (bas W l)) =
      -∑ k, ∑ l, h (s.T (bas W k) (bas W l)) (Y (turn W (bas W k)) (bas W l)) := by
    have r := rot_one (W := W) (fun x y => ∑ l, h (s.T x (bas W l)) (Y y (bas W l)))
      (fun x y z => by simp only [s.T_add,map_add,LinearMap.add_apply,Finset.sum_add_distrib])
      (fun r x z => by simp only [s.T_smul,map_smul,LinearMap.smul_apply,Finset.smul_sum])
      (fun z x y => by
        simp only [Y,map_add,LinearMap.add_apply,add_apply,Finset.sum_add_distrib]; ring)
      (fun r z x => by
        simp only [Y,map_smul,LinearMap.smul_apply,smul_apply,← smul_add,Finset.smul_sum])
    exact r
  -- the curl is antisymmetric
  let Z : W → W → E := fun v w => s.j (s.Db v w)+Y (turn W v) w
  have TZ : ∀ v w, s.T v w = Z v w-Z w v := fun v w => by
    simp only [T,Z,Y,map_sub]; abel
  have sk : ∑ k, ∑ l, h (s.T (bas W k) (bas W l)) (Z (bas W l) (bas W k)) =
      -∑ k, ∑ l, h (s.T (bas W k) (bas W l)) (Z (bas W k) (bas W l)) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [s.T_skew,map_neg,LinearMap.neg_apply]
  have rhs : ∑ k, ∑ l, h (s.T (bas W k) (bas W l)) (s.T (bas W k) (bas W l)) =
      2*∑ k, ∑ l, h (s.T (bas W k) (bas W l)) (Z (bas W k) (bas W l)) := by
    have e : ∀ k l, h (s.T (bas W k) (bas W l)) (s.T (bas W k) (bas W l)) =
        h (s.T (bas W k) (bas W l)) (Z (bas W k) (bas W l))-
          h (s.T (bas W k) (bas W l)) (Z (bas W l) (bas W k)) := fun k l => by
      rw [← map_sub,← TZ]
    simp_rw [e,Finset.sum_sub_distrib]
    rw [sk]; ring
  rw [rhs]
  have e : ∀ k l, (h (s.T' (bas W k) (bas W k) (bas W l)+s.Q (bas W k) (s.T (bas W k) (bas W l)))
        (s.j (s.b (bas W l)))+h (s.T (bas W k) (bas W l)) (s.j (s.Db (bas W k) (bas W l))))-
      (h (s.T' (bas W k) (turn W (bas W k)) (bas W l)+
          s.Q (bas W k) (s.T (turn W (bas W k)) (bas W l))) (s.b (bas W l))+
        h (s.T (turn W (bas W k)) (bas W l)) (s.Db (bas W k) (bas W l))) =
      h (s.T' (bas W k) (bas W k) (bas W l)+s.Q (bas W k) (s.T (bas W k) (bas W l)))
        (s.j (s.b (bas W l)))-h (s.T' (bas W k) (turn W (bas W k)) (bas W l)) (s.b (bas W l))-
      h (s.T (turn W (bas W k)) (bas W l)) (Y (bas W k) (bas W l))+
        h (s.T (bas W k) (bas W l)) (s.j (s.Db (bas W k) (bas W l))) := fun k l => by
    have eY : h (s.T (turn W (bas W k)) (bas W l)) (Y (bas W k) (bas W l)) =
      h (s.T (turn W (bas W k)) (bas W l)) (s.Db (bas W k) (bas W l))+
        h (s.T (turn W (bas W k)) (bas W l)) (s.Q (bas W k) (s.b (bas W l))) := map_add _ _ _
    rw [map_add h (s.T' (bas W k) (turn W (bas W k)) (bas W l)),LinearMap.add_apply,hQ (bas W k)
      (s.T (turn W (bas W k)) (bas W l)),eY]
    ring
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [z₁,z₂,r₁]
  simp only [Z,map_add,Finset.sum_add_distrib]
  ring
end CurlJet
end Jets

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
