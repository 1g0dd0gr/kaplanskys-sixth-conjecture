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
public import LeanK6.LinkInvariants.Embeddings.Band
public import LeanK6.LinkInvariants.Embeddings.Sections

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open Set Filter Topology

variable [TopologicalSpace C] {L : SphereLink C}

structure Approximation (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) (δ : ℝ)
    {n : ℕ} [NeZero n] (v w : C → Fin n → E3) : Prop extends Band F S h δ v w where
  vertices : ∀ c, NearbyFin ((L.project S h).curve c) (v c)
  field : ∀ c, NearbyFin ((F.project S h).vector c) (w c)

structure Mesh (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) (δ : ℝ)
    (n : ℕ) [NeZero n] : Prop where
  count : 3 ≤ n
  radius : 0 < δ
  reference : RibbonEmbedded (L.project S h).curve (F.project S h).vector δ
  realize : ∀ v w : C → Fin n → E3, xyRegular v →
    (∀ c, NearbyFin ((L.project S h).curve c) (v c)) →
    (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
    Approximation F S h δ v w

variable [Finite C] {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {δ : ℝ}

section Fixed
variable [NeZero n] (m : Mesh F S h δ n)

include m in
theorem Mesh.vertices :
    ∃ v : C → Fin n → E3, xyRegular v ∧ (∀ c, NearbyFin ((L.project S h).curve c) (v c)) ∧
      ∀ w : C → Fin n → E3, (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
        Approximation F S h δ v w := by
  obtain ⟨v,r,hv⟩ := exists_regular_nearby (L.project S h).curve n
  exact ⟨v,r,hv,fun w => m.realize v w r hv⟩

include m in
theorem Mesh.sample :
    ∃ v : C → Fin n → E3,
      Approximation F S h δ v (fun c => samplesFin ((F.project S h).vector c) n) := by
  obtain ⟨v,_,_,all⟩ := m.vertices
  exact ⟨v,all _ (fun c => samplesFin_nearby _ _)⟩

include m in
theorem Mesh.sample_scan :
    ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w), ∃! es, Sweep a.toPolygon es := by
  obtain ⟨v,a⟩ := m.sample
  exact ⟨v,_,a,a.toPolygon.sweep⟩

end Fixed

variable [DiscreteTopology C]

theorem chart_mesh (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Mesh F S h δ n := by
  obtain ⟨δ,hd,he,hp⟩ := F.exists_ambient_radius S h
  refine ⟨δ,hd,he,?_⟩
  filter_upwards [hp,eventually_ge_atTop 3] with n hp' hn inst
  refine ⟨hn,hd,he,?_⟩
  intro v w r hv hw
  obtain ⟨path,ambient⟩ := hp' v w hv hw
  exact ⟨Band.of_path hn r hd path ambient,hv,hw⟩

theorem positive_mesh (F : SphereFraming L) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
        ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Mesh F S h δ n := by
  obtain ⟨S,pos,h⟩ := L.exists_positive_chart
  exact ⟨S,h,pos,chart_mesh F S h⟩

theorem chart_approximation (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ v : C → Fin n → E3,
        Approximation F S h δ v (fun c => samplesFin ((F.project S h).vector c) n) := by
  obtain ⟨δ,hd,_,hp⟩ := chart_mesh F S h
  refine ⟨δ,hd,?_⟩
  filter_upwards [hp] with n hn inst
  exact hn.sample

theorem sphere_approximation (F : SphereFraming L) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
        ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w), ∃! es, Sweep a.toPolygon es := by
  obtain ⟨S,h,pos,δ,hd,_,hp⟩ := positive_mesh F
  refine ⟨S,h,pos,δ,hd,?_⟩
  filter_upwards [hp] with n hn inst
  exact hn.sample_scan

end LeanK6.Divisibility.Spatial
end

