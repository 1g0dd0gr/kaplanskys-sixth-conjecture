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
public import LeanK6.SphereIntegrality.FamiliesOfForms.FormFamily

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
variable {K W : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W} {N : X → Bld K W n}
open Finset
open scoped Classical
namespace Profile
variable (S : Profile D ρ N) {p : X} {z : D.E}

theorem chart_near (k : z ∈ ball 0 (D.r p)) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ i, ‖S.localForm p z (S.branch (D.c p z) (D.c p y) i) - S.localForm p y i‖ < ε := by
  filter_upwards [(S.chart_strict k).near_refinement (S.local_inj k) e,(S.chart_strict k).ortho,
    isOpen_ball.mem_nhds k] with y h o l
  obtain ⟨f,r,u⟩ := h _ _ _ (S.chart_strict l) (S.full _)
  rw [S.branch_def r o]
  exact u

theorem hol_near (k : z ∈ ball 0 (D.r p)) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ i, ‖hol (S.localForm p y i) -
      hol (S.localForm p z (S.branch (D.c p z) (D.c p y) i))‖ < ε := by
  have l (i : S.ι (D.c p z)) : ∀ᶠ d in 𝓝 (0:ℝ), ∀ v : Covec D.E,
      ‖S.localForm p z i - v‖ < d → ‖hol v - hol (S.localForm p z i)‖ < ε := by
    obtain ⟨b,a,m⟩ := Metric.continuousAt_iff.mp
      (holL.continuous.continuousAt (x := S.localForm p z i)) _ e
    filter_upwards [gt_mem_nhds a] with t w v h
    rw [norm_sub_rev,← dist_eq_norm] at h
    rw [← dist_eq_norm]
    exact m (h.trans w)
  have t : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨_,q,u⟩ := (t.and ((eventually_all.mpr l).filter_mono nhdsWithin_le_nhds)).exists
  exact (S.chart_near k q).mono fun _ b i => u _ _ (b i)

variable [FiniteDimensional K W] [CharZero K]

def localFamily (p : X) : FormFamily D.E where
  U := ball 0 (D.r p)
  op := isOpen_ball
  ι z := S.ι (D.c p z)
  ξ z i := hol (S.localForm p z i)
  m z := S.mult (D.c p z)
  pos z := S.positive _
  rank := finrank K W
  total z := (S.parts _).mass_total
  classOf z y := S.branch (D.c p z) (D.c p y)
  inj _ h := hol_injective.comp (S.local_inj h)
  self _ := S.self _
  near _ h _ e := S.hol_near h e
  group z h := by
    let _ := D.top
    exact (Chart.cont h).eventually (S.branch_mass _)

theorem regular_frame (k : z ∈ ball 0 (D.r p)) {b : Basis (Fin n) K W}
    {f : Fin n → D.E → ℂ} (s : ∀ i, HoloAt (f i) z)
    (h : ∀ᶠ y in 𝓝 z, (N (D.c p y)).val = wnorm b fun i => (f i y).re) :
    ∃ g : Fin n → (S.localFamily p).ι z, Function.Surjective g ∧
      (∀ i, (S.localFamily p).ξ z (g i) = fderiv ℂ (f i) z) ∧
      ∀ i, (S.localFamily p).m z i = ∑ _j ∈ Finset.univ.filter (fun j => g j = i), 1 := by
  have a := Pieces.axes_strict b (F := N ∘ D.c p) s h
  obtain ⟨g,r,t⟩ := (S.chart_strict k).refinement (S.local_inj k) a (Pieces.axes_full b)
  have u := a.ortho.self_of_nhds
  have v := (S.chart_strict k).ortho.self_of_nhds
  refine ⟨g,t.surjective u (S.full _),fun i => ?_,fun i => ?_⟩
  · apply eq_of_re
    ext w
    exact (hol_re _ _).trans (congrArg (fun L : Covec D.E => L w) (r i))
  simpa only [Pieces.axes_mass,localFamily,mult] using t.mass_eq u v i

theorem regular_trace (k : z ∈ ball 0 (D.r p)) {b : Basis (Fin n) K W}
    {f : Fin n → D.E → ℂ} (s : ∀ i, HoloAt (f i) z)
    (h : ∀ᶠ y in 𝓝 z, (N (D.c p y)).val = wnorm b fun i => (f i y).re)
    (G : FormSpace D.E → ℂ) :
    (S.localFamily p).trace (fun y i => G ((S.localFamily p).ξ y i)) z =
      ∑ i, G (fderiv ℂ (f i) z) := by
  obtain ⟨g,_,e,t⟩ := S.regular_frame k s h
  unfold FormFamily.trace
  rw [← sum_fiberwise _ g (fun i => G (fderiv ℂ (f i) z))]
  refine sum_congr rfl fun i _ => ?_
  rw [t,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_one,one_mul,← e,(mem_filter.mp hj).2]

theorem regular_exact (k : z ∈ ball 0 (D.r p)) {b : Basis (Fin n) K W}
    {f : Fin n → D.E → ℂ} (s : ∀ i, HoloAt (f i) z)
    (h : ∀ᶠ y in 𝓝 z, (N (D.c p y)).val = wnorm b fun i => (f i y).re) :
    (S.localFamily p).ExactAt z := by
  obtain ⟨g,m,e,_⟩ := S.regular_frame k s h
  intro i
  obtain ⟨l,rfl⟩ := m i
  refine ⟨f l,by rw [e];exact (s l).differentiableAt.hasFDerivAt,?_⟩
  filter_upwards [isOpen_ball.mem_nhds k,h.eventually_nhds,
    eventually_all.mpr fun i => (s i).eventually] with y hy d a
  obtain ⟨g,_,e,_⟩ := S.regular_frame hy a d
  exact ⟨g l,by rw [e];exact (a l).differentiableAt.hasFDerivAt⟩

end Profile

end Tilt
end SphereIntegrality
end
