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

public import LeanK6.Rigidity.SphereComparisons.Sphere
public import LeanK6.Rigidity.SphereComparisons.FramePadding
public import LeanK6.Rigidity.Cohomology.Sphere.AuxiliaryDisk
public import LeanK6.Rigidity.AnnularTwists.Tangent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 860000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4600

/-!
# Eigenvalues at arbitrary multiplicities

Lift a spherical class to the framed disk, append pairs in the fixed auxiliary disk
and descend again. The original block is a direct summand for this particular
operator. An eigenvector maps to a nonzero eigenvector with the same eigenvalue.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.TraceBounds.AntipodeTrace LeanK6.GroundField FourFaces
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Common

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A := J)))
  (H : Integral k J) (m : ℕ)

theorem pad_length {α : Type*} {p : List α} (q : List α) (h : 3 ≤ p.length) :
    3 ≤ (p ++ q).length := by
  rw [List.length_append]
  exact h.trans (Nat.le_add_right _ _)

local notation "V" => fun w => invSpace (Label.act (word e w))
local notation "G" => fun (w : List (Fin n)) (hw : 3 ≤ w.length)
    (y : Special.SL (Fin w.length)) => FundamentalGroup (SphereSpace w hw) (sphereBase w hw y)

open FramedMotion

abbrev mappingLinear (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) :=
  (fullLinear e T hs p h y).comp (vectorIdentify p h y).symm.toMonoidHom

theorem mapping_identify (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (g : G p h y) :
    mappingLinear e T hs p h y (vectorIdentify p h y g) = fullLinear e T hs p h y g := by
  change fullLinear e T hs p h y ((vectorIdentify p h y).symm (vectorIdentify p h y g)) = _
  rw [MulEquiv.symm_apply_apply]

theorem mapping_endpoint (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {s : young p.get} (A : Representative p s) :
    mappingLinear e T hs p h y (smoothClassOf p (fromAffine p (endpoint p A))) =
      framedAction p (curlUnit e T hs) (artinAction e T p) (diskElement p A) := by
  rw [← vectorIdentify_push p h y A,mapping_identify,full_read]

include H in
theorem sphere_fixed (p : List (Fin n)) (h : 3 ≤ p.length)
    (y : Special.SL (Fin p.length)) :
    ∃ q : List (Fin n), (∀ i, m ≤ tally (p ++ q) i) ∧
      ∃ (a : V p →ₗ[k] V (p ++ q)) (b : V (p ++ q) →ₗ[k] V p),
      Function.LeftInverse b a ∧ ∀ g : SmoothTangentClasses p,
        ∃ (s : young p.get) (t : young (p ++ q).get)
          (A : Representative p s) (B : Representative (p ++ q) t),
          Matched.Common (by simp) (Matched.auxiliary _ _) A B ∧
          smoothClassOf p (fromAffine p (endpoint p A)) = g ∧
          let u := smoothClassOf (p ++ q) (fromAffine (p ++ q) (endpoint (p ++ q) B))
          (∀ x, mappingLinear e T hs (p ++ q) (pad_length q h) 1 u (a x) =
            a (mappingLinear e T hs p h y g x)) ∧
          (∀ v, b (mappingLinear e T hs (p ++ q) (pad_length q h) 1 u v) =
            mappingLinear e T hs p h y g (b v)) := by
  obtain ⟨q, count, a, b, inv, commute⟩ := framed_extension e T hs H p m
  refine ⟨q, count, a, b, inv, ?_⟩
  intro g
  obtain ⟨s₀,A₀,rfl⟩ := smooth_disk_representative p h g
  obtain ⟨u,ext,ha,hb⟩ := commute (diskElement p A₀)
  obtain ⟨s,t,A,B,hA,hB,hD⟩ := Matched.realize_extended ext (Matched.auxiliary _ _)
  refine ⟨s,t,A,B,hD,?_,?_,?_⟩
  · rw [← vectorIdentify_push p h y A,← vectorIdentify_push p h y A₀,hA]
  · intro x
    rw [mapping_endpoint,mapping_endpoint,hB]
    exact ha x
  intro v
  rw [mapping_endpoint,mapping_endpoint,hB]
  exact hb v

include H in
theorem sphere_section (p : List (Fin n)) (h : 3 ≤ p.length)
    (y : Special.SL (Fin p.length)) :
    ∃ q : List (Fin n), (∀ i, m ≤ tally (p ++ q) i) ∧
      ∃ (a : V p →ₗ[k] V (p ++ q)) (b : V (p ++ q) →ₗ[k] V p),
      Function.LeftInverse b a ∧ ∀ g : G p h y,
        ∃ u : G (p ++ q) (pad_length q h) 1,
          (∀ x, fullLinear e T hs (p ++ q) (pad_length q h) 1 u (a x) =
            a (fullLinear e T hs p h y g x)) ∧
          (∀ v, b (fullLinear e T hs (p ++ q) (pad_length q h) 1 u v) =
            fullLinear e T hs p h y g (b v)) := by
  obtain ⟨q, count, a, b, inv, commute⟩ := sphere_fixed e T hs H m p h y
  refine ⟨q, count, a, b, inv, ?_⟩
  intro g
  obtain ⟨s,t,A,B,_,_,ha,hb⟩ := commute (vectorIdentify p h y g)
  refine ⟨framedSpherePush (p ++ q) (pad_length q h) 1
    (diskElement (p ++ q) B),?_,?_⟩
  · intro x
    have e₁ := ha x
    rw [← vectorIdentify_push (p ++ q) (pad_length q h) 1 B,mapping_identify,
      mapping_identify] at e₁
    exact e₁
  intro v
  have e₂ := hb v
  rw [← vectorIdentify_push (p ++ q) (pad_length q h) 1 B,mapping_identify,
    mapping_identify] at e₂
  exact e₂

def HighUnits : Prop :=
  ∀ (w : List (Fin n)) (hw : 3 ≤ w.length), (∀ i, m ≤ tally w i) →
    ∀ u : G w hw 1, UnitEigen (fullLinear e T hs w hw 1 u)

include H in
theorem sphere_units_of_high (high : HighUnits e T hs m)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) (g : G p h y) :
    UnitEigen (fullLinear e T hs p h y g) := by
  intro z hz
  obtain ⟨q, count, a, b, inv, commute⟩ := sphere_section e T hs H m p h y
  obtain ⟨u, ha, _⟩ := commute g
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  apply high _ (pad_length q h) count u
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := a x) ?_
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,
    fun he => hx.2 (inv.injective (he.trans (map_zero a).symm))⟩
  rw [ha, hx.apply_eq_smul, map_smul]

include H in
theorem disk_units_of_high [Nonempty (Fin n)] (high : HighUnits e T hs m)
    (p : List (Fin n)) (g : DiskBraids.colored p) :
    UnitEigen (artinAction e T p g) := by
  refine braid_units_of_high_multiplicity e T hs H (max m 3) ?_ p g
  intro w count u
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have hw : 3 ≤ w.length := (max_le_iff.mp (count i)).2.trans List.count_le_length
  have h := high w hw (fun i => (max_le_iff.mp (count i)).1)
    (framedSpherePush w hw 1 (braid w u))
  rw [full_read, framedAction_braid] at h
  exact h

include H in
theorem disk_traces_of_high [IsAlgClosed k] [Nonempty (Fin n)]
    (high : HighUnits e T hs m) (p : List (Fin n)) (g : loops e T p) :
    IsIntegral ℤ (LinearMap.trace k _ (fixedAction e T p g)) := by
  obtain ⟨u, rfl⟩ := artinLoops_surj (letter e) T p g
  exact trace_of_units (disk_units_of_high e T hs H m high p u)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
