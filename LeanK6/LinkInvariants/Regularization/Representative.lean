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

public import LeanK6.LinkInvariants.Regularization.Sphere
public import LeanK6.LinkInvariants.Regularization.Diagram
public import LeanK6.LinkInvariants.Embeddings.Presentation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Statements.Links Set Function Filter Topology

variable {C : Type*} {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {ε δ : ℝ}

def twistedPair (S : Stereo) (v : Fin n → E3) (ε : ℝ) (k : ℤ) : ℝ → SpherePair :=
  liftPair S (curve v ε) (deriv (curve v ε)) (twistedBoard (deriv (curve v ε)) k)

variable [TopologicalSpace C]

structure Representative (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (δ : ℝ) (v w : C → Fin n → E3) (ε : ℝ) : Prop extends FramedRounding v w ε where
  corrected : ProjectedFraming F S h v w
  embedding : EmbeddingPath (track F S h v w ε δ)
  ambient : ∃ A : AmbientIsotopy S3, RibbonPath F S h v w ε δ A

namespace Representative

variable (q : Representative F S h δ v w ε)

def isotopy : AmbientIsotopy S3 := q.ambient.choose

theorem path : RibbonPath F S h v w ε δ q.isotopy := q.ambient.choose_spec

def link : SphereLink C := q.path.spherical 1

def frame : SphereFraming q.link := q.path.framing 1

theorem avoids : q.link.Avoids S := q.path.avoids 1

theorem project_curve (i : C) : (q.link.project S q.avoids).curve i = curve (v i) ε :=
  q.path.curve_end i

theorem project_field (i : C) : (q.frame.project S q.avoids).vector i = curve (w i) ε :=
  q.path.vector_end i

theorem realizes_band (i : C) (t : ℝ) (a : Icc (-δ) δ) :
    (q.isotopy.flow 1 (S.toSphere (ribbon ((L.project S h).curve i)
      ((F.project S h).vector i) t a)) : E4) = q.frame.band S q.avoids i t a :=
  q.path.track_band 1 i t a

theorem realizes_frame (i : C) (t : ℝ) :
    HasDerivAt (fun a : ℝ => (q.isotopy.flow 1 (S.toSphere
      (ribbon ((L.project S h).curve i) ((F.project S h).vector i) t a)) : E4))
        (q.frame.vector i t) 0 :=
  q.path.track_vector 1 i t

include q

theorem correction_iff (k : C → ℤ) :
    SmoothCorrection v w ε k ↔ F.corrections S h v = k :=
  q.toFramedRounding.correction_iff q.corrected k

theorem works : SmoothCorrection v w ε (F.corrections S h v) :=
  (q.correction_iff _).mpr rfl

theorem unique : ∃! k : C → ℤ, SmoothCorrection v w ε k :=
  q.toFramedRounding.unique_correction q.corrected

theorem winding (i : C) :
    HasWinding (normalLoop (deriv (curve (v i) ε)) (curve (w i) ε)) (F.corrections S h v i) := by
  have he := (q.compatible i).correction_eq.trans (q.corrected.winding_eq i)
  rw [← he]
  exact (q.compatible i).direction.hasWinding (q.compatible i).transverse

theorem orientation (i : C) (t : ℝ) :
    let d := deriv (curve (v i) ε) t
    0 < Stereo.basis4.det (outward S (curve (v i) ε t) ![d, blackboard d, quarterTurn d]) :=
  positive_outward q.corrected.positive _ ((q.compatible i).direction.nonvertical t)

theorem spherical (i : C) :
    SpherePairHomotopy (smoothPair F i) (twistedPair S (v i) ε (F.corrections S h v i)) := by
  have hp := q.path.tangent_homotopy i
  rw [q.path.end_pair] at hp
  exact hp.trans ((q.works i).lift S (curve_smooth _ q.toRounding.width).continuous
    (periodic_curve _ _) (q.compatible i).direction.continuous (q.compatible i).direction.periodic)

theorem presentation [Finite C] {B : Type} (color : C → B) :
    ∃! J : FramedLink B, ∃ k, SmoothCorrection v w ε k ∧ Presents q.polygon color k J := by
  refine ⟨q.polygon.link color (F.corrections S h v),
    ⟨_,q.works,q.polygon.presents color _⟩,?_⟩
  rintro J ⟨k,hk,hJ⟩
  rw [(q.correction_iff _).mp hk]
  exact hJ.eq

end Representative

variable [Finite C] [DiscreteTopology C]

theorem chart_representatives (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (hp : S.Positive) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      xyRegular v → (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Representative F S h δ v w ε := by
  obtain ⟨δ,hd,ha⟩ := exists_ribbon_path F S h
  refine ⟨δ,hd,?_⟩
  filter_upwards [ha, F.eventually_corrected S h hp, (L.project S h).eventually_embeddedFin,
    eventually_ge_atTop 3] with n hn hc he hh inst v w hr hv hw
  have emb : Embedded (fun i => polygonFin (v i)) := by
    simpa only [deformFin_one] using he v hv 1 ⟨zero_le_one,le_rfl⟩
  let p : Polygon v := ⟨hh,hr,emb⟩
  have a := hc v w hv hw p.projected
  filter_upwards [eventually_framed p (w := w) (fun i => (a.component i).transverse)]
    with ε hε
  obtain ⟨hpath,hA⟩ := hn v w hv hw ε hε.toRounding.width
  exact ⟨hε,a,hpath,hA⟩

theorem chart_approximations (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (hp : S.Positive) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ ρ : ℝ, ∀ v w : C → Fin n → E3,
      Approximation F S h ρ v w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Representative F S h δ v w ε := by
  obtain ⟨δ,hd,ha⟩ := chart_representatives F S h hp
  refine ⟨δ,hd,?_⟩
  filter_upwards [ha] with n hn inst ρ v w a
  exact hn v w a.regular a.vertices a.field

theorem sphere_representatives (F : SphereFraming L) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ v : C → Fin n → E3, xyRegular v ∧
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) ∧
      ∀ w : C → Fin n → E3, (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Representative F S h δ v w ε := by
  obtain ⟨S,hp,h⟩ := L.exists_positive_chart
  obtain ⟨δ,hd,ha⟩ := chart_representatives F S h hp
  refine ⟨S,h,hp,δ,hd,?_⟩
  filter_upwards [ha] with n hn inst
  obtain ⟨v,hr,hv⟩ := exists_regular_nearby (L.project S h).curve n
  exact ⟨v,hr,hv,fun w hw => hn v w hr hv hw⟩

theorem sphere_witness (F : SphereFraming L) (N : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ n ≥ N, ∃ _ : NeZero n, ∃ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) ∧
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) ∧
      ∃ ε ∈ Ioo (0 : ℝ) η, Representative F S h δ v w ε := by
  obtain ⟨S,h,hp,δ,hd,ha⟩ := sphere_representatives F
  obtain ⟨n,hn,hN,h₀⟩ := (ha.and ((eventually_ge_atTop N).and (eventually_gt_atTop 0))).exists
  let _ : NeZero n := ⟨h₀.ne'⟩
  obtain ⟨v,_,hv,hw⟩ := hn
  let w := fun i => samplesFin ((F.project S h).vector i) n
  have hw' (i) : NearbyFin ((F.project S h).vector i) (w i) := samplesFin_nearby _ _
  obtain ⟨ε,he,hlt⟩ := ((hw w hw').and (eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)))).exists
  exact ⟨S,h,hp,δ,hd,n,hN,inferInstance,v,w,hv,hw',ε,⟨he.toRounding.width.1,hlt⟩,he⟩

end LeanK6.Divisibility.Regularization
