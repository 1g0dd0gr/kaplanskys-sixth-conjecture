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

public import LeanK6.Rigidity.Cohomology.Sphere.InvariantEval
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.FiniteQuotient
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.Projective

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.SphereDescent
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid DiskBraids
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5400

theorem invariantCover {α:Type*} (p:List α) (h:3≤p.length)
    (m:Ideal (invariantRing p h)) [m.IsMaximal]:
    ∃d:invariantRing p h,d∉m ∧ Algebra.FormallySmooth ℂ (Localization.Away d):=by
  let E:=plateFor p h
  let := Fintype.ofFinite (young p.get)
  exact chart_cover E.action E.smooth.formallySmooth E.free m

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.SphereDescent
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid DiskBraids
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600

theorem invariantPresentation {α:Type*} (p:List α) (h:3≤p.length):
    Algebra.FinitePresentation ℂ (invariantRing p h):=by
  let E:=plateFor p h
  let := E.smooth
  let := Fintype.ofFinite (young p.get)
  exact fixed_finite_presentation E.action

/-- The displayed smooth quasi-projective model: in fact X is affine. -/
theorem invariantSmooth {α:Type*} (p:List α) (h:3≤p.length):
    Algebra.Smooth ℂ (invariantRing p h):=by
  let := invariantPresentation p h
  exact patch_smooth (fun m _=>invariantCover p h m)

theorem smooth_connected {α:Type*} (p:List α) (h:3≤p.length):
    Algebra.Smooth ℂ (invariantRing p h) ∧ PathConnectedSpace (Character (invariantRing p h)) ∧
      ∃e:SphereSpace p h ≃ₜ Character (invariantRing p h),
        ∀x,e (sphereProject p h x) = restrict (plateFor p h).action ((plateFor p h).read x):=
  ⟨invariantSmooth p h,sphereInvariantPath p h,sphereInvariantHomeo p h,sphereInvariantHomeo_on p h⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end

namespace LeanK6.SphereDescent

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- Evaluating complex characters on algebra generators realizes the pointwise
topology as the topology of a closed subspace of affine space. -/
theorem evaluation_closed {I : Type} [Fintype I] (g : I → A)
    (gen : Algebra.adjoin ℂ (Set.range g) = ⊤) :
    Topology.IsClosedEmbedding (fun x : Character A => fun i : I => x (g i)) := by
  let ev : Character A → I → ℂ := fun x i => x (g i)
  have hev : Continuous ev := continuous_pi fun i => char_eval_cont (g i)
  -- Each evaluation on A extends to a continuous function of the generator coordinates.
  have extend (a : A) :
      ∃ f : (I → ℂ) → ℂ, Continuous f ∧ ∀ x : Character A, f (ev x) = x a := by
    have ha : a ∈ Algebra.adjoin ℂ (Set.range g) := Algebra.eq_top_iff.mp gen a
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact ⟨fun z => z i, continuous_apply i, fun _ => rfl⟩
    | algebraMap r =>
      exact ⟨fun _ => algebraMap ℂ ℂ r, continuous_const, fun x => (x.commutes r).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨f, hf, hfx⟩ := ha
      obtain ⟨k, hk, hkx⟩ := hb
      exact ⟨fun z => f z + k z, hf.add hk, fun x => by simp only [hfx, hkx, map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨f, hf, hfx⟩ := ha
      obtain ⟨k, hk, hkx⟩ := hb
      exact ⟨fun z => f z * k z, hf.mul hk, fun x => by simp only [hfx, hkx, map_mul]⟩
  choose F hF hFx using extend
  let recover : (I → ℂ) → A → ℂ := fun z a => F a z
  have hrecover : Continuous recover := continuous_pi hF
  have hcomp : recover ∘ ev = (fun x : Character A => fun a : A => x a) :=
    funext fun x => funext fun a => hFx a x
  change Topology.IsClosedEmbedding ev
  refine ⟨Topology.IsEmbedding.of_comp hev hrecover ?_, ?_⟩
  · rw [hcomp]
    exact charEmbedding
  -- The character identities and the generator values persist on the closure.
  · apply closure_subset_iff_isClosed.mp
    intro z hz
    have agree {f k : (I → ℂ) → ℂ} (hf : Continuous f) (hk : Continuous k)
        (h : ∀ x : Character A, f (ev x) = k (ev x)) : f z = k z := by
      have heq : Set.EqOn f k (Set.range ev) := by
        rintro _ ⟨x, rfl⟩
        exact h x
      exact heq.closure hf hk hz
    let x : Character A :=
      { toFun := fun a => F a z
        map_one' := agree (hF 1) continuous_const (fun u => (hFx 1 u).trans (map_one u))
        map_zero' := agree (hF 0) continuous_const (fun u => (hFx 0 u).trans (map_zero u))
        map_add' := fun a b => agree (hF (a + b)) ((hF a).add (hF b))
          (fun u => by simp only [Pi.add_apply, hFx, map_add])
        map_mul' := fun a b => agree (hF (a * b)) ((hF a).mul (hF b))
          (fun u => by simp only [Pi.mul_apply, hFx, map_mul])
        commutes' := fun r => agree (hF (algebraMap ℂ A r)) continuous_const
          (fun u => (hFx _ u).trans (u.commutes r)) }
    exact ⟨x, funext fun i => agree (hF (g i)) (continuous_apply i) (hFx (g i))⟩

/-- A finite type complex algebra admits a closed affine realization of its characters. -/
theorem evaluation_exists [Algebra.FiniteType ℂ A] :
    ∃ (n : ℕ) (g : Fin n → A), Algebra.adjoin ℂ (Set.range g) = ⊤ ∧
      Topology.IsClosedEmbedding (fun x : Character A => fun i : Fin n => x (g i)) := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  have gen : Algebra.adjoin ℂ (Set.range (φ ∘ MvPolynomial.X)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, ← MvPolynomial.aeval_unique φ]
    exact (AlgHom.range_eq_top φ).mpr hφ
  exact ⟨n, φ ∘ MvPolynomial.X, gen, evaluation_closed A _ gen⟩

end LeanK6.SphereDescent

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic

open Topology
open LeanK6.SphereDescent
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)

/-- Evaluating invariant regular functions on the spherical quotient. -/
def evaluation {n : ℕ} (g : Fin n → invariantRing p h) :
    C(SphereSpace p h, Fin n → ℂ) where
  toFun x i := sphereInvariantHomeo p h x (g i)
  continuous_toFun := continuous_pi fun i =>
    (char_eval_cont (g i)).comp (sphereInvariantHomeo p h).continuous

@[simp] theorem evaluation_apply {n : ℕ} (g : Fin n → invariantRing p h)
    (x : SphereSpace p h) (i : Fin n) :
    evaluation p h g x i = invariantEval p h (g i) x := rfl

theorem evaluation_closed {n : ℕ} (g : Fin n → invariantRing p h)
    (gen : Algebra.adjoin ℂ (Set.range g) = ⊤) :
    IsClosedEmbedding (evaluation p h g) :=
  (SphereDescent.evaluation_closed (invariantRing p h) g gen).comp
    (sphereInvariantHomeo p h).isClosedEmbedding

theorem evaluation_exists :
    ∃ (n : ℕ) (g : Fin n → invariantRing p h), Algebra.adjoin ℂ (Set.range g) = ⊤ ∧
      IsClosedEmbedding (evaluation p h g) := by
  let := invariantPresentation p h
  obtain ⟨n, g, gen, _⟩ := SphereDescent.evaluation_exists (invariantRing p h)
  exact ⟨n, g, gen, evaluation_closed p h g gen⟩

/-- Coordinates and presentation for the initial projective compactification.
Its closure is not assumed smooth, and its boundary is not assumed normal-crossing. -/
structure InitialCompactification where
  n : ℕ
  g : Fin n → invariantRing p h
  gen : Algebra.adjoin ℂ (Set.range g) = ⊤

/-- The finite presentation of the invariant ring supplies the projective model. -/
def initialCompactification : InitialCompactification p h :=
  let e := evaluation_exists p h
  ⟨e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.1⟩

namespace InitialCompactification

variable {p h} (D : InitialCompactification p h)

abbrev Affine (D : InitialCompactification p h) := Fin D.n → ℂ
abbrev MatrixSpace (D : InitialCompactification p h) :=
  Option (Fin D.n) → Option (Fin D.n) → ℂ

def eval : C(SphereSpace p h, D.Affine) := evaluation p h D.g

theorem closed_eval : IsClosedEmbedding D.eval := evaluation_closed p h D.g D.gen

abbrev Z : Type := ProjectiveChart.Z D.eval

instance compactSpace : CompactSpace D.Z := ProjectiveChart.compactSpace_Z D.eval

def enter : C(SphereSpace p h, D.Z) := ProjectiveChart.toZ D.eval

theorem dense_enter : DenseRange D.enter := ProjectiveChart.denseRange_toZ _

theorem open_enter : IsOpenEmbedding D.enter := ProjectiveChart.isOpenEmbedding_toZ D.closed_eval

theorem chart_enter : Set.range D.enter = {z : D.Z | z.val none none ≠ 0} :=
  ProjectiveChart.range_toZ D.closed_eval

def inclusion : D.Z → D.MatrixSpace := Subtype.val

theorem closed_inclusion : IsClosedEmbedding D.inclusion :=
  ⟨IsEmbedding.subtypeVal, by
    change IsClosed (Set.range (Subtype.val : D.Z → D.MatrixSpace))
    rw [Subtype.range_coe]
    exact isClosed_closure⟩

def projector : C({v : Option (Fin D.n) → ℂ // v ≠ 0}, D.MatrixSpace) :=
  ProjectiveChart.pi

theorem projector_smul (v : Option (Fin D.n) → ℂ) (hv : v ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    D.projector ⟨a • v, smul_ne_zero ha hv⟩ = D.projector ⟨v, hv⟩ :=
  ProjectiveChart.pi_smul v hv a ha

end InitialCompactification
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open LeanK6.ProjectiveChart Topology Algebraic
variable {α:Type*} (p:List α) (h:3≤p.length)

/-- A finite linear system on the affine spherical quotient, without base points
there. Its graph closure records a projective modification at infinity only. -/
structure LinearSystem (D:InitialCompactification p h) where
  rank : ℕ
  sectionFn : Fin rank → invariantRing p h
  free : ∀x:SphereSpace p h, (fun i=>invariantEval p h (sectionFn i) x)≠0

namespace LinearSystem
variable {p h} {D:InitialCompactification p h} (L:LinearSystem p h D)

abbrev Index := Option (Fin D.n) × Fin L.rank

def values : C(SphereSpace p h,{u:Fin L.rank→ℂ // u≠0}) :=
  ⟨fun x=>⟨evaluation p h L.sectionFn x,L.free x⟩,(evaluation p h L.sectionFn).continuous.subtype_mk _⟩

abbrev coordinates := segre (affineLift D.eval) L.values
abbrev Space : Type := projectiveClosure L.coordinates
abbrev includeX : C(SphereSpace p h,L.Space):=projectiveEntry L.coordinates
abbrev over : C(L.Space,D.Z) := segreLeft (affineLift D.eval) L.values

theorem proper_model : CompactSpace L.Space ∧ IsOpenEmbedding L.includeX ∧
    DenseRange L.includeX ∧
    (∀ x, L.over (L.includeX x) = D.enter x) ∧
    Set.range L.includeX = {z:L.Space | (L.over z).val none none ≠ 0} :=
  ⟨inferInstance,isOpenEmbedding_affineSegre L.values D.closed_eval,
    dense_projectiveEntry _,segreLeft_entry _ _,affineSegreEntry_range L.values D.closed_eval⟩

def coordinatesFn (i:L.Index) : invariantRing p h :=
  (i.1.elim 1 D.g) * L.sectionFn i.2

theorem read (x:SphereSpace p h) :
    (fun i=>invariantEval p h (L.coordinatesFn i) x)=(L.coordinates x).val :=by
  funext i
  change sphereInvariantHomeo p h x (_ * _) = _
  rw [map_mul]
  rcases i with ⟨_|i,j⟩
  · change sphereInvariantHomeo p h x 1 * _ = _
    rw [map_one]
    rfl
  · rfl

end LinearSystem
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
