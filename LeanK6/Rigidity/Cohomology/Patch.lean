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

public import LeanK6.Rigidity.Cohomology.Chart
public import LeanK6.Rigidity.Cohomology.Restrict

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, line 824. For a finite-monodromy gauge on a normal-crossing chart, the
restriction of the given direct image is augmented to the ambient resolution and to
the local Deligne complex. Both arrows are quasi-isomorphisms. In particular the
degree-zero sheaf of the latter is the ordinary direct image and there are no higher
cohomology sheaves.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

open SNC
open scoped Classical

universe u v
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 1100
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {j : C(X,Y)} {J : Type} [Fintype J] [Nonempty J]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type u} [AddCommGroup V] [Module ℂ V]
  {I : Type v} (P : Patch J F j) (inj : Function.Injective j)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)
  (r : ℕ) [NeZero r] (x : Poly J true × F)
  (T : Gauge (D.pullback P.part) (tangentPower J r) x)

local notation "Y₀" => Poly J false × F
local notation "D₀" => D.pullback P.part

abbrev chart : Sh Y₀ := (restrict P.whole P.full).obj (directImage D j)

def ambientCycles (U : Opens Y₀) :
    Sec (chart P D) U ≃+ cyclesOn (ambientDiff J r F D₀ x T 0) U :=
  ((P.identification inj D U).trans (directLinear J r F D₀ x T U U.isOpen)).toAddEquiv

theorem ambientCycles_natural {U W : Opens Y₀} (h : U ≤ W) (s : Sec (chart P D) W) :
    res (ambientTerm J r F D₀ x T 0) h (ambientCycles P inj D r x T W s).val =
      (ambientCycles P inj D r x T U (res (chart P D) h s)).val :=
  initial_natural J r F D₀ x T W.isOpen U.isOpen h (P.identification inj D W s)

def deligneCycles (U : Opens Y₀) :
    Sec (chart P D) U ≃+ cyclesOn (deligneDiff J r F D₀ x T 0) U :=
  (P.cycleMap inj D r x T U U.isOpen).toAddEquiv

theorem deligneCycles_natural {U W : Opens Y₀} (h : U ≤ W) (s : Sec (chart P D) W) :
    res (deligneTerm J r F D₀ x T 0) h (deligneCycles P inj D r x T W s).val =
      (deligneCycles P inj D r x T U (res (chart P D) h s)).val :=
  P.cycleMap_natural inj D r x T U.isOpen W.isOpen h s

local notation "a" => ambientCycles P inj D r x T
local notation "ha" => ambientCycles_natural P inj D r x T
local notation "b" => deligneCycles P inj D r x T
local notation "hb" => deligneCycles_natural P inj D r x T

include inj in
/-- Test a positive cohomology group of the chart restriction on any open by the
finite-cover flabby resolution. -/
theorem chart_acyclic_iff (U : Opens Y₀) (n : ℕ) :
    AcyclicOn (chart P D) U n ↔ ∀ t : localDegree J r F D₀ x T U (n+1),
      diff J r F D₀ x T U (n+1) t = 0 →
        ∃ s : localDegree J r F D₀ x T U n, diff J r F D₀ x T U n s = t :=
  FlabbySteps.acyclic_of_complex (chart P D)
    (ambientTerm J r F D₀ x T) (ambientDiff J r F D₀ x T) (ambient_complex J r F D₀ x T)
    (fromCycles _ a ha) (fromCycles_zero _ a ha) (fromCycles_mono _ a ha)
    (fromCycles_exact _ a ha) (ambient_positive J r F D₀ x T)
    (ambient_flabby J r F D₀ x T) U n

def unshifted : (CochainComplex.single₀ (Sh Y₀)).obj (chart P D) ⟶
    deligne J r F D₀ x T :=
  augment _ _ _ (deligne_complex J r F D₀ x T)
    (fromCycles _ b hb) (fromCycles_zero _ b hb)

theorem unshifted_quasiIso : QuasiIso (unshifted P inj D r x T) :=
  augment_quasiIso _ _ _ (deligne_complex J r F D₀ x T)
    (fromCycles _ b hb) (fromCycles_zero _ b hb)
    (fromCycles_mono _ b hb) (fromCycles_exact _ b hb)
    (deligne_positive J r F D₀ x T)


def punctured (J : Type) [Fintype J] [Nonempty J] (F : Type u)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (U : Opens (Poly J false × F)) :
    Opens (Poly J false × F) :=
  ⟨(U : Set _) \ center J F, U.isOpen.sdiff (core_closed J F)⟩

include inj T in
/-- On sufficiently small complements of the deepest stratum the
positive cohomology of the direct image vanishes below its codimension. -/
theorem chart_acyclic (U : Opens Y₀) (y : Y₀) (hy : y ∈ U) (hc : y ∈ center J F) :
    ∃ W : Opens Y₀, y ∈ W ∧ W ≤ U ∧ ∀ n : ℕ, n+1 < Fintype.card J →
      AcyclicOn (chart P D) (punctured J F W) n := by
  obtain ⟨W, ho, hw, h, ac⟩ := trunc_exact J r F D₀ x T U.isOpen y ⟨hy, hc⟩
  refine ⟨⟨W, ho⟩, hw, h, ?_⟩
  intro n hn
  apply (chart_acyclic_iff P inj D r x T (punctured J F ⟨W, ho⟩) n).mpr
  intro t e
  let t' : truncation J r F D₀ x T W (n+1) := ⟨t, fun _ => e, fun h' => (hn.not_ge h').elim⟩
  have e' : truncDiff J r F D₀ x T W (n+1) t' = 0 := Subtype.ext e
  obtain ⟨s, hs⟩ := ac n t' e'
  exact ⟨s.val, congrArg Subtype.val hs⟩

theorem patch_quasiIso (z : F) (h : Unchanged J F D₀ z) :
    ∃ (s : ℕ) (hs : 0 < s), letI : NeZero s := ⟨hs.ne'⟩
      ∃ u : Poly J true, polyPower J s u = middle J ∧
        ∃ t : Gauge D₀ (tangentPower J s) (u,z),
          QuasiIso (unshifted P inj D s (u,z) t) := by
  obtain ⟨s, hs, u, hu, t, _⟩ := h
  letI : NeZero s := ⟨hs.ne'⟩
  exact ⟨s, hs, u, hu, t, unshifted_quasiIso P inj D s (u,z) t⟩

end LeanK6.PeriodMaps.Sphere.Geo.Derived

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Derived

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 1100
set_option maxRecDepth 5000

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {I : Type*}
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

/-- The direct image recovers the original local system on the open set.
The comparison map is a quasi-isomorphism on each normal-crossing chart. -/
theorem local_deligne (h : A.IsMiddle D) :
    Nonempty ((restrict j A.emb).obj (directImage D j) ≅ localSystem D) ∧
    ∀ y, letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
      ∃ (s : ℕ) (hs : 0 < s), letI : NeZero s := ⟨hs.ne'⟩
      ∃ u : Poly (Fin (A.count y)) true, polyPower _ s u = SNC.middle _ ∧
        ∃ t : Gauge (D.pullback (A.patch y).part) (tangentPower _ s) (u, 0),
          QuasiIso (unshifted (A.patch y) A.emb.injective D s (u, 0) t) := by
  refine ⟨⟨restrictPush j A.emb (localSystem D)⟩, ?_⟩
  intro y
  letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
  exact patch_quasiIso (A.patch y) A.emb.injective D 0 (h y)

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
