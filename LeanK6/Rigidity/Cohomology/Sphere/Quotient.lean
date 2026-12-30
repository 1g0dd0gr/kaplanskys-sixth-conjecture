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

public import LeanK6.Rigidity.Cohomology.Sphere.Fixed
public import LeanK6.Rigidity.Cohomology.Sphere.Algebraic
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Restriction to the finite fixed algebra is proper on complex
points. Compactness is coordinatewise, so it needs no finite
presentation assumption beyond the monic orbit equations. -/
noncomputable section
namespace LeanK6.SphereDescent
open Set Filter Polynomial Metric Topology
open scoped Classical Polynomial BigOperators NNReal
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {A G : Type} [CommRing A] [Algebra ℂ A] [Group G]
  (σ : G →* (A ≃ₐ[ℂ] A))

def charTopology (A : Type) [CommRing A] [Algebra ℂ A] : TopologicalSpace (Character A) :=
  TopologicalSpace.induced (fun u : Character A => fun z : A => u z) inferInstance

instance charTop : TopologicalSpace (Character A) := charTopology A

theorem charEmbedding : IsEmbedding (fun u : Character A => fun z : A => u z) :=
  ((show Function.Injective (fun u : Character A => fun z : A => u z) from
    fun _ _ e => DFunLike.ext' e)).isEmbedding_induced

instance charHausdorff : T2Space (Character A) := (charEmbedding (A:=A)).t2Space

theorem char_eval_cont (a : A) : Continuous (fun u : Character A => u a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem restrict_continuous : Continuous (restrict σ) :=
  continuous_induced_rng.mpr (continuous_pi (fun a => char_eval_cont a.val))

variable [Fintype G]

theorem roots_of_restrict (u : Character A) (a : A) :
    ((orbitPoly σ a).map (restrict σ u).toRingHom).IsRoot (u a) := by
  rw [Polynomial.IsRoot.def]
  change ((orbitPoly σ a).map (u.toRingHom.comp (fixed σ).val.toRingHom)).eval (u a)=0
  rw [← Polynomial.map_map,orbitPoly_map,Polynomial.map_prod,←Polynomial.coe_evalRingHom,map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1:G))
  simp [Polynomial.map_sub]

theorem coordinate_bounded {𝒰 : Ultrafilter (Character A)} {c : Character (fixed σ)}
    (hc : Tendsto (restrict σ) 𝒰 (𝓝 c)) (a : A) :
    ∃ R : ℝ, ∀ᶠ u : Character A in 𝒰, u a ∈ closedBall (0:ℂ) R := by
  let p := orbitPoly σ a
  let s := Finset.range p.natDegree
  let M : ℝ≥0 := s.sup (fun j => ‖c (p.coeff j)‖₊) + 1
  refine ⟨↑(M+1),?_⟩
  have h (j : ℕ) (hj : j∈s) :
      ∀ᶠ u : Character A in 𝒰, ‖restrict σ u (p.coeff j)‖₊ < M := by
    have lim : Tendsto (fun u : Character A => ‖restrict σ u (p.coeff j)‖₊) 𝒰
        (𝓝 ‖c (p.coeff j)‖₊) :=
      continuous_nnnorm.continuousAt.tendsto.comp
        (((char_eval_cont (p.coeff j)).continuousAt.tendsto).comp hc)
    have e : ‖c (p.coeff j)‖₊ ≤ s.sup (fun j => ‖c (p.coeff j)‖₊) := Finset.le_sup (f:=fun i => ‖c (p.coeff i)‖₊) hj
    exact lim.eventually_lt_const (e.trans_lt (lt_add_of_pos_right _ zero_lt_one))
  filter_upwards [s.eventually_all.mpr h] with u hu
  let q := p.map (restrict σ u).toRingHom
  have pm : p.Monic := orbitPoly_monic σ a
  have qm : q.Monic := pm.map _
  have qr : q.IsRoot (u a) := roots_of_restrict σ u a
  have bound : q.cauchyBound ≤ M+1 := by
    rw [Polynomial.cauchyBound,qm,nnnorm_one,div_one,add_le_add_iff_right]
    apply Finset.sup_le
    intro j hj
    have ej : q.natDegree=p.natDegree := pm.natDegree_map _
    rw [ej] at hj
    change ‖(p.map (restrict σ u).toRingHom).coeff j‖₊ ≤ M
    rw [Polynomial.coeff_map]
    exact (hu j hj).le
  rw [Metric.mem_closedBall,dist_zero_right]
  exact_mod_cast ((qr.norm_lt_cauchyBound qm.ne_zero).le.trans bound :
    ‖u a‖₊ ≤ M+1)

theorem restrict_proper : IsProperMap (restrict σ) := by
  apply isProperMap_iff_ultrafilter_of_t2.mpr
  refine ⟨restrict_continuous σ,?_⟩
  intro 𝒰 c hc
  have oneCoordinate (a : A) :
      ∃ z : ℂ, Tendsto (fun u : Character A => u a) 𝒰 (𝓝 z) := by
    obtain ⟨R,hR⟩ := coordinate_bounded σ hc a
    let v : Ultrafilter ℂ := 𝒰.map (fun u : Character A => u a)
    have mem : closedBall (0:ℂ) R ∈ v := hR
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) R).ultrafilter_le_nhds' v mem
    exact ⟨z,hz⟩
  choose t ht using oneCoordinate
  let u : Character A :=
    { toFun := t
      map_one' := tendsto_nhds_unique (ht 1)
        (by simpa only [map_one] using!
          (tendsto_const_nhds : Tendsto (fun _ : Character A => (1:ℂ)) 𝒰 (𝓝 1)))
      map_zero' := tendsto_nhds_unique (ht 0)
        (by simpa only [map_zero] using!
          (tendsto_const_nhds : Tendsto (fun _ : Character A => (0:ℂ)) 𝒰 (𝓝 0)))
      map_mul' := fun a b => tendsto_nhds_unique (ht (a*b))
        (by simpa only [map_mul] using! (ht a).mul (ht b))
      map_add' := fun a b => tendsto_nhds_unique (ht (a+b))
        (by simpa only [map_add] using! (ht a).add (ht b))
      commutes' := fun r => tendsto_nhds_unique (ht (algebraMap ℂ A r))
        (by simpa only [AlgHom.commutes,Algebra.algebraMap_self_apply] using!
          (tendsto_const_nhds : Tendsto (fun _ : Character A => r) 𝒰 (𝓝 r))) }
  refine ⟨u,?_⟩
  change Tendsto id 𝒰 (𝓝 u)
  apply (charEmbedding (A:=A)).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  exact ht

abbrev Orbit := Quotient (orbitSetoid σ)

def orbitMk (u : Character A) : Orbit σ := Quotient.mk (orbitSetoid σ) u

theorem orbitMk_surjective : Function.Surjective (orbitMk σ) :=
  fun t => Quotient.inductionOn t (fun u => ⟨u,rfl⟩)

theorem orbitMk_quotient : IsQuotientMap (orbitMk σ) :=
  @isQuotientMap_quotient_mk' (Character A) inferInstance (orbitSetoid σ)

def quotientMap : Orbit σ → Character (fixed σ) :=
  Quotient.lift (restrict σ) (fun u v h => (restrict_fiber σ u v).mpr h)

theorem quotientMap_bijective : Function.Bijective (quotientMap σ) := by
  constructor
  · intro u v
    induction u using Quotient.inductionOn'
    induction v using Quotient.inductionOn'
    intro e
    apply Quotient.sound
    exact (restrict_fiber σ _ _).mp e
  · intro c
    obtain ⟨u,hu⟩ := restrict_surjective σ c
    exact ⟨orbitMk σ u,hu⟩

theorem quotientMap_continuous : Continuous (quotientMap σ) :=
  (orbitMk_quotient σ).continuous_iff.mpr (restrict_continuous σ)

theorem quotientMap_closed : IsClosedMap (quotientMap σ) := by
  intro S hS
  let q : Character A → Orbit σ := orbitMk σ
  have eq : quotientMap σ '' S = restrict σ '' (q ⁻¹' S) := by
    ext c
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,rfl⟩ := orbitMk_surjective σ v
      exact ⟨u,hv,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨q u,hu,rfl⟩
  rw [eq]
  exact (restrict_proper σ).isClosedMap _ (hS.preimage (orbitMk_quotient σ).continuous)

def quotientHomeo : Orbit σ ≃ₜ Character (fixed σ) :=
  (Equiv.ofBijective (quotientMap σ) (quotientMap_bijective σ)).toHomeomorphOfContinuousClosed
    (quotientMap_continuous σ) (quotientMap_closed σ)

theorem quotientHomeo_on (u : Character A) :
    quotientHomeo σ (orbitMk σ u) = restrict σ u := rfl

end LeanK6.SphereDescent
end
/-!
Identification of the framed sphere quotient with auxiliary special linear factor and
the complex points of its fixed algebra.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.SphereDescent
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open Set Topology
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4850
set_option synthInstance.maxHeartbeats 150000

variable {m : ℕ} {h : 3≤m} {P : Subgroup (Geo.Perm m)}

abbrev upstairsAction (m : ℕ) (h : 3≤m) (P : Subgroup (Geo.Perm m)) :=
  Special.sphereAction P (framedFor m h P)

theorem plate_rel (E : Plate m h P) (x y : (byLength m h).Space × Special.SL (Fin m)) :
    (upstairsAction m h P).setoid.r x y ↔ (orbitSetoid E.action).r (E.read x) (E.read y) := by
  change (∃g : P, (upstairsAction m h P).move g x = y) ↔
    (∃g : P, E.read y = SphereDescent.translate E.action (E.read x) g)
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g,(E.equivariant g x).symm⟩
  · rintro ⟨g,e⟩
    exact ⟨g,E.read.injective ((E.equivariant g x).symm.trans e.symm)⟩

def plateOrbit (E : Plate m h P) : (upstairsAction m h P).Space ≃ₜ Orbit E.action := by
  let T := upstairsAction m h P
  let f : T.Space → Orbit E.action := Quotient.map E.read (fun x y e => (plate_rel E x y).mp e)
  let u : Orbit E.action → T.Space := Quotient.map E.read.symm (fun x y e => by
    apply (plate_rel E _ _).mpr
    rw [E.read.apply_symm_apply,E.read.apply_symm_apply]
    exact e)
  have q : IsQuotientMap T.project := @isQuotientMap_quotient_mk' _ _ T.setoid
  refine ⟨⟨f,u,?_ ,?_⟩,?_ ,?_⟩
  · intro x
    induction x using Quotient.inductionOn'
    exact congrArg T.project (E.read.symm_apply_apply _)
  · intro x
    induction x using Quotient.inductionOn'
    exact congrArg (orbitMk E.action) (E.read.apply_symm_apply _)
  · apply q.continuous_iff.mpr
    exact (orbitMk_quotient E.action).continuous.comp E.read.continuous
  · apply (orbitMk_quotient E.action).continuous_iff.mpr
    exact q.continuous.comp E.read.symm.continuous

def plateInvariantHomeo (E : Plate m h P) :
    (upstairsAction m h P).Space ≃ₜ Character (fixed E.action) := by
  letI := Fintype.ofFinite P
  exact (plateOrbit E).trans (quotientHomeo E.action)

theorem plateInvariantHomeo_on (E : Plate m h P)
    (x : (byLength m h).Space × Special.SL (Fin m)) :
    plateInvariantHomeo E ((upstairsAction m h P).project x) =
      restrict E.action (E.read x) := rfl

abbrev invariantRing {α : Type*} (p : List α) (h : 3≤p.length) :
    Subalgebra ℂ (plateFor p h).A := fixed (plateFor p h).action

def sphereInvariantHomeo {α : Type*} (p : List α) (h : 3≤p.length) :
    SphereSpace p h ≃ₜ Character (invariantRing p h) := plateInvariantHomeo (plateFor p h)

theorem sphereInvariantHomeo_on {α : Type*} (p : List α) (h : 3≤p.length)
    (x : (byLength p.length h).Space × Special.SL (Fin p.length)) :
    sphereInvariantHomeo p h (sphereProject p h x) =
      restrict (plateFor p h).action ((plateFor p h).read x) :=
  plateInvariantHomeo_on (plateFor p h) x

theorem sphereInvariantPath {α : Type*} (p : List α) (h : 3≤p.length) :
    PathConnectedSpace (Character (invariantRing p h)) := by
  letI := spherePath p h
  exact (sphereInvariantHomeo p h).surjective.pathConnectedSpace (sphereInvariantHomeo p h).continuous

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end
