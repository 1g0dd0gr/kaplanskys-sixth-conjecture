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
public import LeanK6.SphereIntegrality.WeightProfiles.LocalForms

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}
open Module
variable {K W : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] [CharZero K] [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W}
    [MeasurableSpace D.E] [BorelSpace D.E]
open Finset
open scoped Classical
namespace Profile
variable [Nontrivial D.E] [FiniteDimensional K W] (U : EMap D n ρ)
    (S : Profile D ρ U.u) (m : 0 < n) {p : X} {z : D.E}

theorem reg_power (h : z ∈ (U.harmonicNorm m).reg p) (k : ℕ) (v : Fin k → D.E) :
    (S.localFamily p).trace ((S.localFamily p).monomial v) z =
      (2:ℂ)^k * (U.harmonicNorm m).G k p z v := by
  obtain ⟨b,f,s,a⟩ := (U.harmonicNorm m).frame p z h.1 h.2
  rw [(U.harmonicNorm m).G_reg k h,
    (U.harmonicNorm m).form_eq k h (fun i => (s i).differentiableAt) a,
    _root_.sum_apply,mul_sum]
  unfold FormFamily.monomial
  rw [S.regular_trace h.1 (b := b) s a (fun x => ∏ i, x (v i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [tens_apply,_root_.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,card_univ,Fintype.card_fin,← mul_assoc,← mul_pow]
  norm_num

theorem power_test (h : z ∈ ball 0 (D.r p)) (k : ℕ) (v : Fin k → D.E) :
    (S.localFamily p).trace ((S.localFamily p).monomial v) z =
      (2:ℂ)^k * (U.harmonicNorm m).G k p z v := by
  let A := S.localFamily p
  let H := U.harmonicNorm m
  have t : ContinuousAt (A.trace (A.monomial v)) z :=
    A.cont_test (F := fun x => ∏ i, x (v i)) h (by fun_prop)
  let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => D.E) ℂ v
  have u : ContinuousAt (fun y => (2:ℂ)^k * L (H.G k p y)) z :=
    continuousAt_const.mul (L.continuous.continuousAt.comp
      ((H.G_holo k p).continuousOn.continuousAt (isOpen_ball.mem_nhds h)))
  have := H.reg_dense h
  apply tendsto_nhds_unique_of_eventuallyEq
    (t.continuousWithinAt (s := H.reg p)) (u.continuousWithinAt (s := H.reg p))
  filter_upwards [self_mem_nhdsWithin] with y e using S.reg_power U m e k v

include m in
theorem holomorphic (p : X) : (S.localFamily p).Holomorphic := by
  let H := U.harmonicNorm m
  constructor
  · intro k v
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => D.E) ℂ v
    have u : DifferentiableOn ℂ (fun y => (2:ℂ)^k * L (H.G k p y)) (ball 0 (D.r p)) :=
      (L.differentiable.comp_differentiableOn (H.G_holo _ _)).const_mul _
    exact u.congr fun _ e => S.power_test U m e k v
  intro z h
  have k := H.reg_dense (q := p) h
  change ∃ᶠ y in 𝓝 z, (S.localFamily p).ExactAt y
  by_contra! e
  obtain ⟨y,u,v⟩ := ((show ∀ᶠ y in 𝓝[H.reg p] z, y ∈ H.reg p from self_mem_nhdsWithin).and
    (e.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b,f,s,a⟩ := H.frame p y u.1 u.2
  exact v (S.regular_exact u.1 (b := b) s a)

end Profile

end Tilt
end SphereIntegrality
end
