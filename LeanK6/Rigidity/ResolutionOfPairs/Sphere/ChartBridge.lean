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

public import LeanK6.Rigidity.ResolutionOfPairs.ComplexImage
public import LeanK6.Rigidity.ResolutionOfPairs.LocalCharts
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.TangentRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The smooth compactification of the framed spherical quotient

The quotient is the character space of its smooth invariant algebra. In a
pivot chart, the Euclidean closure used in the manuscript agrees with the
zero locus of the equations of the projective image. We use the density
of the open complement of the distinguished row in that zero locus.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem

open ColoredDisk.FramedLifts
open LeanK6.ProjectiveChart LeanK6.SphereResolution LeanK6.SphereDescent
open Algebraic Topology MvPolynomial
open scoped Classical

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7400
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 3400

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
    {D : InitialCompactification p h}

def unitCoordinates (D : InitialCompactification p h) :
    Option (Fin D.n) → invariantRing p h := fun i => i.elim 1 D.g

theorem unitCoordinates_gen (D : InitialCompactification p h) :
    Algebra.adjoin ℂ (Set.range (unitCoordinates D)) = ⊤ := by
  apply top_unique
  rw [← D.gen]
  apply Algebra.adjoin_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨some i,rfl⟩

abbrev sphereFamily (L : LinearSystem p h D) :=
  ResolutionCharts.productFamily (unitCoordinates D) L.sectionFn

theorem patchImage_resolution [Algebra.FiniteType ℂ (invariantRing p h)]
    (L : LinearSystem p h D) (hg : Ideal.span (Set.range L.sectionFn) = ⊤)
    (k : L.Index) :
    patchImage k (projectiveClosure L.coordinates) =
      zeroLocus ℂ (ResolutionCharts.chartIdeal ℂ (sphereFamily L) k) :=
  ResolutionCharts.projective_chart_zeroLocus
    (sphereInvariantHomeo p h) (sphereInvariantHomeo p h).surjective
    (unitCoordinates D) L.sectionFn none rfl (unitCoordinates_gen D) hg L.coordinates
    (fun x i => congrFun (L.read x) i) k

theorem polynomialPatches_of_resolution [Algebra.FiniteType ℂ (invariantRing p h)]
    (L : LinearSystem p h D) (hg : Ideal.span (Set.range L.sectionFn) = ⊤) (m : ℕ)
    (hcharts : ∀ (i : Option (Fin D.n)) (j : Fin L.rank) (x : L.Index → ℂ),
      x ∈ zeroLocus ℂ (ResolutionCharts.chartIdeal ℂ (sphereFamily L) (i,j)) →
      ResolutionCharts.PolynomialSNCAt (ResolutionCharts.chartIdeal ℂ (sphereFamily L) (i,j))
        (X (none,j)) m x) :
    ∀ y : ↥((Set.range L.includeX)ᶜ), Nonempty (L.AlgebraicPatch m y.val) := by
  intro y
  obtain ⟨k,hk⟩ := exists_pivot (projectiveClosure_subset L.coordinates y.val.property)
  have hpatch := patchImage_resolution L hg k
  have hy : L.pivotVec k y.val ∈ zeroLocus ℂ (ResolutionCharts.chartIdeal ℂ (sphereFamily L) k) := by
    rw [← hpatch]
    exact ⟨_,y.val.property,hk,rfl⟩
  obtain ⟨w,r,c,F,N,hw,hc,hcard,hN,hD,hV,hB⟩ :=
    (hcharts k.1 k.2 (L.pivotVec k y.val) hy).transverse
  have cont (t : MvPolynomial L.Index ℂ) : Continuous (fun x => eval x t) := by
    induction t using MvPolynomial.induction_on with
    | C a => simpa only [eval_C] using continuous_const (y := a)
    | add p q hp hq => simpa only [map_add] using! hp.add hq
    | mul_X p i hp => simpa only [map_mul, eval_X] using! hp.mul (continuous_apply i)
  refine L.algebraicPatch_of_transverse y.property k hk r c hc hcard
    {x | eval x w ≠ 0} (isOpen_ne_fun (cont w) continuous_const) hw F N hN ?_ ?_ hD
  · intro x hx
    rw [hV x hx, ← hpatch]
    exact ⟨fun ⟨z,hz,hp,he⟩ => ⟨⟨z,hz⟩,hp,he⟩,
      fun ⟨z,hp,he⟩ => ⟨z.val,z.property,hp,he⟩⟩
  · intro x hx hF
    simpa only [eval_X] using hB x ((hV x hx).mp hF) hx

def ofSections [Algebra.FiniteType ℂ (invariantRing p h)]
    (D : InitialCompactification p h) {n : ℕ} (g : Fin n → invariantRing p h)
    (hg : Ideal.span (Set.range g) = ⊤) : LinearSystem p h D := by
  have hfree (x : SphereSpace p h) : (fun i => invariantEval p h (g i) x) ≠ 0 := by
    obtain ⟨i,hi⟩ := (ResolutionCharts.span_eq_top_iff (k := ℂ) g).mp hg
      (sphereInvariantHomeo p h x)
    exact fun he => hi (congrFun he i)
  exact ⟨n,g,hfree⟩

theorem linearSystem_of_sections [Algebra.FiniteType ℂ (invariantRing p h)]
    (D : InitialCompactification p h) {n m : ℕ} (g : Fin n → invariantRing p h)
    (hg : Ideal.span (Set.range g) = ⊤)
    (hcharts : ∀ (i : Option (Fin D.n)) (j : Fin n) (x : Option (Fin D.n) × Fin n → ℂ),
      x ∈ zeroLocus ℂ (ResolutionCharts.chartIdeal ℂ
        (ResolutionCharts.productFamily (unitCoordinates D) g) (i,j)) →
      ResolutionCharts.PolynomialSNCAt (ResolutionCharts.chartIdeal ℂ
        (ResolutionCharts.productFamily (unitCoordinates D) g) (i,j)) (X (none,j)) m x) :
    ∃ L : LinearSystem p h D, L.PolynomialSNC := by
  let L := ofSections D g hg
  exact ⟨L,m,polynomialPatches_of_resolution L hg m hcharts⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
end
