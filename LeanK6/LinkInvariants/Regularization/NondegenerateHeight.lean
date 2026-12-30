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

public import LeanK6.LinkInvariants.Regularization.Representative
public import LeanK6.LinkInvariants.Regularization.Events

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Set Function Filter Topology

variable {C : Type*} [TopologicalSpace C] [Finite C] {L : SphereLink C}
  {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {ε δ : ℝ}

structure NondegenerateHeight (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (δ : ℝ) (v w : C → Fin n → E3) (ε : ℝ) : Prop extends Representative F S h δ v w ε where
  ordered : OrderedSweep v ε polygon.events

theorem eventually_morse
    (hrep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Representative F S h δ v w ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), NondegenerateHeight F S h δ v w ε := by
  obtain ⟨_,q⟩ := hrep.exists
  filter_upwards [hrep, eventually_ordered q.polygon q.polygon.swept] with ε qr ho
  exact ⟨qr,ho⟩

namespace NondegenerateHeight

variable (m : NondegenerateHeight F S h δ v w ε) {i j : C} {s t : ℝ}

include m

theorem critical (hc : deriv (height v ε i) t = 0) :
    deriv (deriv (height v ε i)) t ≠ 0 ∧
    ∃! e, e ∈ m.polygon.events ∧ e.move.vertex = some (hub n i t) ∧
      movedLevel v ε e = height v ε i t := by
  obtain ⟨hd,hn⟩ := critical_nondegenerate m.polygon m.toRounding.width hc
  exact ⟨hd.deriv ▸ hn, m.ordered.critical_event hc⟩

theorem double_point (hd : Distinct i j s t) (he : imageCurve v ε i s = imageCurve v ε j t) :
    LinearIndependent ℝ ![deriv (imageCurve v ε i) s,deriv (imageCurve v ε j) t] ∧
    curve (v i) ε s 2 ≠ curve (v j) ε t 2 ∧
    ∀ (k : C) (u : ℝ), imageCurve v ε k u = imageCurve v ε i s →
      (k = i ∧ ∃ a : ℤ, u = s + a) ∨ (k = j ∧ ∃ a : ℤ, u = t + a) := by
  have hc : Crossing (fun i => curve (v i) ε) i j s t := ⟨hd,he⟩
  refine ⟨m.toRounding.image_transverse hc, hc.depth m.toRounding.embedded, ?_⟩
  intro k u hu
  by_cases hx : Distinct k i u s
  · have hk : Crossing (fun i => curve (v i) ε) k i u s := ⟨hx,hu⟩
    exact Or.inr (m.toRounding.no_triple hk.symm hc)
  · exact Or.inl (not_not.mp hx)

end NondegenerateHeight

variable [DiscreteTopology C]

theorem chart_morse (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) (hp : S.Positive) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      xyRegular v → (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), NondegenerateHeight F S h δ v w ε := by
  obtain ⟨δ,hd,ha⟩ := chart_representatives F S h hp
  refine ⟨δ,hd,?_⟩
  filter_upwards [ha] with n hn inst v w hr hv hw
  exact eventually_morse (hn v w hr hv hw)

theorem sphere_morse (F : SphereFraming L) (N : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ n ≥ N, ∃ _ : NeZero n, ∃ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) ∧
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) ∧
      ∃ ε ∈ Ioo (0 : ℝ) η, NondegenerateHeight F S h δ v w ε := by
  obtain ⟨S,h,hp,δ,hd,ha⟩ := sphere_representatives F
  obtain ⟨n,hn,hN,h₀⟩ := (ha.and ((eventually_ge_atTop N).and (eventually_gt_atTop 0))).exists
  let _ : NeZero n := ⟨h₀.ne'⟩
  obtain ⟨v,_,hv,hw⟩ := hn
  let w := fun i => samplesFin ((F.project S h).vector i) n
  have hw' (i) : NearbyFin ((F.project S h).vector i) (w i) := samplesFin_nearby _ _
  obtain ⟨ε,he,hlt⟩ := ((eventually_morse (hw w hw')).and (eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)))).exists
  exact ⟨S,h,hp,δ,hd,n,hN,inferInstance,v,w,hv,hw',ε,⟨he.toRounding.width.1,hlt⟩,he⟩

end LeanK6.Divisibility.Regularization
