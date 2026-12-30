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
public import LeanK6.LinkInvariants.Embeddings.Components

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open Set Filter Topology LeanK6.Statements.Links

variable [TopologicalSpace C] [Finite C] {L : SphereLink C} {F : SphereFraming L}
  {S : Stereo} {h : L.Avoids S} {δ : ℝ}

section Fixed
variable [NeZero n] {v w : C → Fin n → E3}

structure Certificate (a : Approximation F S h δ v w) : Prop where
  core : EmbeddingPath (L.approximation S h v)
  ambient : F.RealizedBy S h v w δ a.toBand.isotopy
  ribbon : RibbonEmbedded (fun c => polygonFin (v c)) (fun c => polygonFin (w c)) δ
  transverse : ∀ c k, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![Framing.edgeVector (v c) k,blend (w c k) (w c (k + 1)) t]
  projected : ∀ c, Framing.ProjectedRegular (v c)
  disjoint : InteriorsDisjoint (cycle C n) (xCoord v) (yCoord v) (zCoord v)
  sweep : ∃! es, Sweep a.toPolygon es
  links : ∀ {A : Type} (color : C → A) (k : C → ℤ),
    ∃! J : FramedLink A, Presents a.toPolygon color k J ∧
      Framing.forget J = Framing.forget (a.toPolygon.plain color)

theorem Approximation.certificate (a : Approximation F S h δ v w) : Certificate a := by
  refine ⟨a.toBand.core_path,a.toBand.realized,a.toBand.ribbon_embedded,
    fun c k _ => a.toBand.transverse c k,a.toPolygon.projected,a.toPolygon.disjoint,
    a.toPolygon.sweep,?_⟩
  intro A color k
  exact ⟨a.toPolygon.link color k,
    ⟨a.toPolygon.presents color k,a.toPolygon.forget color k⟩,fun _ b => b.1.eq⟩

theorem Mesh.given (m : Mesh F S h δ n) (r : xyRegular v)
    (hv : ∀ c, NearbyFin ((L.project S h).curve c) (v c))
    (hw : ∀ c, NearbyFin ((F.project S h).vector c) (w c)) :
    ∃ a : Approximation F S h δ v w, Certificate a :=
  ⟨m.realize v w r hv hw,(m.realize v w r hv hw).certificate⟩

theorem Mesh.generic (m : Mesh F S h δ n) :
    ∃ v : C → Fin n → E3, xyRegular v ∧
      (∀ c, NearbyFin ((L.project S h).curve c) (v c)) ∧
      ∀ w : C → Fin n → E3, (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
        ∃ a : Approximation F S h δ v w, Certificate a := by
  obtain ⟨v,r,hv,h⟩ := m.vertices
  exact ⟨v,r,hv,fun w hw => ⟨h w hw,(h w hw).certificate⟩⟩

theorem Mesh.certificate (m : Mesh F S h δ n) :
    ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w), Certificate a := by
  obtain ⟨v,a⟩ := m.sample
  exact ⟨v,_,a,a.certificate⟩

end Fixed

variable [DiscreteTopology C]

theorem chart_certificates (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
        ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w), Certificate a := by
  obtain ⟨δ,hd,he,hp⟩ := chart_mesh F S h
  refine ⟨δ,hd,he,?_⟩
  filter_upwards [hp] with n hn inst
  exact hn.certificate

theorem sphere_certificates (F : SphereFraming L) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
        ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
          ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w), Certificate a := by
  obtain ⟨S,pos,h⟩ := L.exists_positive_chart
  exact ⟨S,h,pos,chart_certificates F S h⟩

theorem sphere_witness (F : SphereFraming L) (N : ℕ) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
        ∃ (n : ℕ) (_nz : NeZero n), N ≤ n ∧ 3 ≤ n ∧
          ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w), Certificate a := by
  obtain ⟨S,h,pos,δ,hd,he,hp⟩ := sphere_certificates F
  obtain ⟨n,hn,nN,n3⟩ := (hp.and ((eventually_ge_atTop N).and (eventually_ge_atTop 3))).exists
  have nz : NeZero n := ⟨by omega⟩
  exact ⟨S,h,pos,δ,hd,he,n,nz,nN,n3,hn⟩

theorem sphere_empty [IsEmpty C] (F : SphereFraming L) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
        ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w),
          Certificate a ∧ a.toPolygon.events = [] ∧
          ∀ {A : Type} (color : C → A) (k : C → ℤ),
            Presents a.toPolygon color k (FramedLink.none A) := by
  obtain ⟨S,h,pos,δ,hd,_,hp⟩ := sphere_certificates F
  refine ⟨S,h,pos,δ,hd,?_⟩
  filter_upwards [hp] with n hn inst
  obtain ⟨v,w,a,cert⟩ := hn
  exact ⟨v,w,a,cert,a.toPolygon.events_empty,fun color k =>
    a.toPolygon.empty_presentation color k⟩

end LeanK6.Divisibility.Spatial
end

