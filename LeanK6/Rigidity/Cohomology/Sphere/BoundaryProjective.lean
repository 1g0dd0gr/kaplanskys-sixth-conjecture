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

public import LeanK6.Rigidity.Cohomology.Sphere.BoundarySeen
public import LeanK6.Rigidity.Cohomology.Sphere.ProjectiveArc
public import LeanK6.Rigidity.Cohomology.Sphere.BoundaryStable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve PointCollisions
open Geo.Latitude Geo.Latitude.Ramification Atlas.Punctures Filter
open scoped Topology
variable {α : Type*} (p : List α)

theorem nodeArc_trivial_component_frames (x : LocalSystems.Tests p) (m : ℕ) (t : Arc.Rim)
    (i : Fin p.length) :
    let r := Arc.scale.a.val * t.val^m
    let v := (curve p x m t).1.val i
    let w := ((curve p x m t).2 i).val
    let child := inside (leftEnd p x) (width p x) ((route p x).labels i)
    HasDerivAt (fun u : ℂ => if child then (v + u*w)/r else v+u*w)
      (if child then 1 else Complex.I) 0 := by
  dsimp only
  obtain ⟨_,W⟩ := node_rational_coordinates p x m t
  specialize W i
  have nz : Arc.scale.a.val * t.val^m ≠ 0 :=
    mul_ne_zero Arc.scale.a.property.2.2 (pow_ne_zero m t.property.1)
  let v := (curve p x m t).1.val i
  by_cases A : inside (leftEnd p x) (width p x) ((route p x).labels i)
  · simp only [ite_eq_left A] at W ⊢
    rw [W]
    have B : HasDerivAt (fun u : ℂ => v + u * (Arc.scale.a.val * t.val^m))
        (Arc.scale.a.val * t.val^m) 0 := by
      simpa only [one_mul] using!
        (((hasDerivAt_id' (0 : ℂ)).mul_const (Arc.scale.a.val * t.val^m)).const_add v)
    simpa only [div_self nz] using! B.div_const (Arc.scale.a.val * t.val^m)
  · simp only [ite_eq_right A] at W ⊢
    rw [W]
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℂ)).mul_const Complex.I).const_add v)

theorem arc_limit_restrict {Z : Type*} [TopologicalSpace Z] {f : Arc.Rim → Z}
    {F : ℂ → Z} {c : Z} (eq : ∀ t, f t = F t.val)
    (lim : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 c)) :
    Tendsto f (Filter.comap (fun t : Arc.Rim => t.val) (𝓝 (0 : ℂ))) (𝓝 c) := by
  have A : Tendsto (fun t : Arc.Rim => t.val)
      (Filter.comap (fun t : Arc.Rim => t.val) (𝓝 (0 : ℂ))) (𝓝 (0 : ℂ)) :=
    Filter.map_comap_le
  have B : Tendsto (fun t : Arc.Rim => t.val)
      (Filter.comap (fun t : Arc.Rim => t.val) (𝓝 (0 : ℂ))) (𝓟 ({0}ᶜ : Set ℂ)) :=
    tendsto_principal.mpr (Eventually.of_forall fun t => t.property.1)
  have E : f = F ∘ fun t => t.val := funext eq
  rw [E]
  exact lim.comp (by simpa only [inf_idem] using! A.inf B)

theorem projective_arc_limit {Z : Type*} [TopologicalSpace Z] {I : Type*} [Finite I]
    {π : C({u : I → ℂ // u ≠ 0},Z)} (f : Arc.Rim → Z) (F : ℂ → Z) (v : I → ℂ → ℂ)
    (eq : ∀ t, f t = F t.val)
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩)
    (hv : ∀ i, MeromorphicAt (v i) 0)
    (hq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ ht : (fun i => v i t) ≠ 0,
      F t = π ⟨fun i => v i t,ht⟩) :
    ∃ c : Z, Tendsto f (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c) := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨c,hc⟩ := ProjectiveArc.exists_tendsto hπ hv hq
  exact ⟨c,arc_limit_restrict eq hc⟩

theorem corrected_component_frame {m : ℕ} (S : Finset (Fin m)) (w : Frames m)
    {t : ℂ} (nt : t ≠ 0) (i : Fin m) :
    Rotate.Node.componentFrame S w (fun j => if j ∈ S then 1 else 0) t i = (w i).val := by
  rw [Rotate.Node.componentFrame_eq S w _ nt]
  by_cases hi : i ∈ S <;> simp [Rotate.Node.degree,hi]

theorem projective_arc_limit_closed {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {I : Type*} [Finite I] {π : C({u : I → ℂ // u ≠ 0},Z)} {j : X → Z}
    (hj : Topology.IsClosedEmbedding j) (f : Arc.Rim → X) (F : ℂ → X) (v : I → ℂ → ℂ)
    (eq : ∀ t, f t = F t.val)
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩)
    (hv : ∀ i, MeromorphicAt (v i) 0)
    (hq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ ht : (fun i => v i t) ≠ 0,
      j (F t) = π ⟨fun i => v i t,ht⟩) :
    ∃ c : X, Tendsto f (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c) := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨c,hc⟩ := ProjectiveArc.exists_tendsto_of_isClosedEmbedding hj hπ hv hq
  exact ⟨c,arc_limit_restrict eq hc⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve PointCollisions
open Geo.Latitude Geo.Latitude.Ramification Atlas.Punctures Filter
open scoped Topology
variable {α : Type*} (p : List α)

theorem nodeRaw_meromorphic (x : LocalSystems.Tests p) (m : ℕ) :
    ∀ j, MeromorphicAt (fun t => nodeRaw p x m t j) 0 := by
  have ha : MeromorphicAt (fun t : ℂ => Arc.scale.a.val * t^m) 0 :=
    (MeromorphicAt.const _ _).fun_mul ((MeromorphicAt.id 0).fun_pow m)
  rintro (i|i)
  · change MeromorphicAt (fun t => center (leftEnd p x) (width p x) ((route p x).labels i) +
      speed (leftEnd p x) (width p x) ((route p x).labels i) * (Arc.scale.a.val * t^m)) 0
    exact (MeromorphicAt.const _ _).fun_add ((MeromorphicAt.const _ _).fun_mul ha)
  · change MeromorphicAt (fun t => if inside (leftEnd p x) (width p x) ((route p x).labels i)
      then Arc.scale.a.val * t^m else Complex.I) 0
    by_cases H : inside (leftEnd p x) (width p x) ((route p x).labels i)
    · simpa only [ite_eq_left H] using! ha
    · simpa only [ite_eq_right H] using! (MeromorphicAt.const Complex.I 0)

theorem markingRaw_meromorphic (i : Fin p.length) (m : ℕ) :
    ∀ j, MeromorphicAt (fun t => markingRaw p i m t j) 0 := by
  rintro (j|j)
  · exact MeromorphicAt.const _ _
  · change MeromorphicAt (fun t => if j=i then Complex.I*t^m else Complex.I) 0
    by_cases H : j=i
    · simpa only [ite_eq_left H] using!
        ((MeromorphicAt.const Complex.I (0:ℂ)).fun_mul ((MeromorphicAt.id 0).fun_pow m))
    · simpa only [ite_eq_right H] using! (MeromorphicAt.const Complex.I 0)

variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
variable {Z Q : Type*} [TopologicalSpace Z] [TopologicalSpace Q] {I : Type*} [Finite I]
variable (J : Z → Q) (π : C({u : I → ℂ // u ≠ 0},Q))
variable (j : C(SphereSpace p h,Z))

/-- Projective coordinates for the compactification inclusion on the affine source,
with fixed SL coordinate. Only this restriction is used by the test arcs. -/
structure AffineProjectiveCoordinates where
  numerator : I → MvPolynomial (RawSlot p.length) ℂ
  denominator : I → MvPolynomial (RawSlot p.length) ℂ
  good : ∀ (x : Ordered p.length) i, MvPolynomial.eval (rawPoint p x) (denominator i) ≠ 0
  read : ∀ x : Ordered p.length,
    ∃ nz : (fun i => MvPolynomial.eval (rawPoint p x) (numerator i) /
      MvPolynomial.eval (rawPoint p x) (denominator i)) ≠ 0,
      J (j (affineArcMap p h y x)) = π ⟨_,nz⟩

theorem AffineProjectiveCoordinates.arc_limit
    (D : AffineProjectiveCoordinates p h y J π j) (hj : Topology.IsClosedEmbedding J)
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩)
    (a : Arc.Rim → Ordered p.length) (R : ℂ → RawSlot p.length → ℂ)
    (mer : ∀i, MeromorphicAt (fun t => R t i) 0)
    (eq : ∀ t : Arc.Rim, rawPoint p (a t) = R t.val) :
    ∃ c : Z, Tendsto (fun t : Arc.Rim => j (affineArcMap p h y (a t)))
      (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c) := by
  let f : Arc.Rim → Z := fun t => j (affineArcMap p h y (a t))
  let F (t : ℂ) : Z := if H : t ≠ 0 ∧ ‖t‖ ≤ 1 then f ⟨t,H⟩ else f Arc.unit
  let v (i : I) (t : ℂ) :=
    MvPolynomial.eval (R t) (D.numerator i) / MvPolynomial.eval (R t) (D.denominator i)
  refine projective_arc_limit_closed hj f F v (fun t => ?_) hπ (fun i => ?_) ?_
  · simp [F,t.property]
  · exact Rotate.Node.meromorphic_ratio mer _ _
  · have hn : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    have hb : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), ‖t‖ ≤ 1 := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
      simpa [Metric.mem_ball] using! (show dist t 0 < 1 from ht).le
    filter_upwards [hn,hb] with t nt bt
    let z : Arc.Rim := ⟨t,nt,bt⟩
    obtain ⟨nz,hz⟩ := D.read (a z)
    change (fun i => MvPolynomial.eval (rawPoint p (a z)) (D.numerator i) /
      MvPolynomial.eval (rawPoint p (a z)) (D.denominator i)) ≠ 0 at nz
    have ee : rawPoint p (a z) = R t := eq z
    have nz' : (fun i => v i t) ≠ 0 := by simpa only [ee,v] using! nz
    refine ⟨nz',?_⟩
    rw [show F t = f z from dite_eq_left (show t ≠ 0 ∧ ‖t‖ ≤ 1 from ⟨nt,bt⟩)]
    exact hz.trans (congrArg π (Subtype.ext (by simp only [ee,v])))

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
