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

public import LeanK6.Rigidity.Cohomology.ArithmeticInputs
public import LeanK6.Rigidity.Cohomology.Model
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.SchemeModel
public import LeanK6.Rigidity.SphereComparisons.Units

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6 on the smooth affine scheme and its fixed SNC compactification.
The moduli quotient is identified with the analytic space of complex
characters of its invariant ring. Both local systems, their monodromies
and all boundary and cohomology tests are transported to this space.
The arithmetic implication is isolated on this one compactification.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open CategoryTheory
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open Algebraic LocalSystems.Common LeanK6.SphereDescent
open scoped Classical

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 195000
set_option synthInstance.maxSize 7600
set_option maxRecDepth 6900
set_option linter.unusedSectionVars false

namespace ResolvedCompactification

variable {α : Type*} {p : List α} {h : 3 ≤ p.length} {D : InitialCompactification p h}
  (R : ResolvedCompactification D)

/-- The inclusion from the complex characters of the coordinate algebra. -/
abbrev characterMap : C(Character (invariantRing p h), R.L.Space) :=
  R.L.includeX.comp (sphereInvariantHomeo p h).symm.toContinuousMap

abbrev characterBoundary : Boundary R.characterMap R.m :=
  R.charts.reparam (sphereInvariantHomeo p h).symm

theorem character_open :
    Algebra.Smooth ℂ (invariantRing p h) ∧ PathConnectedSpace (Character (invariantRing p h)) ∧
    CompactSpace R.L.Space ∧ Topology.IsOpenEmbedding R.characterMap ∧
    DenseRange R.characterMap := by
  obtain ⟨sm, conn, _⟩ := smooth_connected p h
  obtain ⟨compact, _, dense, _⟩ := R.L.proper_model
  refine ⟨sm, conn, compact, R.characterBoundary.emb, ?_⟩
  intro y
  change y ∈ closure (Set.range (R.L.includeX.comp (sphereInvariantHomeo p h).symm.toContinuousMap))
  rw [range_comp_homeo]
  exact dense y

end ResolvedCompactification

section
variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] {I : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {j : C(X,Y)} {m : ℕ} (A : Boundary j m) (o : X) (W : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

/-- The integrality criterion for a single atlas of a complex local system. -/
abbrev ExtensionCriterion : Prop :=
  let E := W.changeGroup (endZero ℂ V)
  let ρ := Changes.algebra W o
  ConstantOnCharts (localSystem W) V →
  ConstantOnCharts (localSystem E) (TraceFree ℂ V) →
  Constituent.Extension.Irreducible ρ → (Set.range (Adjoint.detChar ρ)).Finite →
  A.JointFinite W → A.JointFinite E →
  ∀ M : Sh Y, A.Deligne E M → Subsingleton (Sheaf.H.{0} M 1) → ProjectiveForm ρ

end

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))
  {D : InitialCompactification p h} (R : ResolvedCompactification D)

abbrev characterBase := sphereInvariantHomeo p h (sphereBase p h y)

/-- The integrality criterion for the individual irreducible
local systems of §4.6 on this smooth affine complex scheme. Its
geometric hypotheses and conclusion use the character space itself. -/
def ResolvedCompactification.Arithmetic : Prop :=
  Algebra.Smooth ℂ (invariantRing p h) → PathConnectedSpace (Character (invariantRing p h)) →
  CompactSpace R.L.Space → Topology.IsOpenEmbedding R.characterMap → DenseRange R.characterMap →
  ∀ (b : Piece e T hs p h y) (B : PieceCharts e T hs p h y b),
    Changes.algebra B (sphereBase p h y) = b.act →
    let W := B.pullback (sphereInvariantHomeo p h).symm.toContinuousMap
    ExtensionCriterion (V := ↥b.W) R.characterBoundary (characterBase p h y) W

include H hr ordered rigidSphere in
theorem form_of_scheme (eg : R.Arithmetic e T hs p h y)
    (b : Piece e T hs p h y) : ProjectiveForm b.act := by
  obtain ⟨B, rep⟩ := piece_system e T hs p h y b
  obtain ⟨marked, _, _, vanish, _⟩ := piece_model_sphere e T hs H p h y b
    hr R.L R.charts R.holomorphic ordered rigidSphere B rep
  have irr : Constituent.Extension.Irreducible (Changes.algebra B (sphereBase p h y)) := by
    rw [rep]
    exact Constituent.Extension.Simple.act_irred b
  have det : (Set.range (Adjoint.detChar (Changes.algebra B (sphereBase p h y)))).Finite := by
    rw [rep]
    exact piece_finite_determinant e T hs hr p h y ordered b
  let q := (sphereInvariantHomeo p h).symm
  have eq : q (characterBase p h y) = sphereBase p h y :=
    (sphereInvariantHomeo p h).symm_apply_apply _
  obtain ⟨lc, lce, ir, det', fw, fe, deligne, zero, _⟩ :=
    R.charts.reparam_inputs B q eq marked irr det vanish
  obtain ⟨sm, conn, compact, emb, dense⟩ := R.character_open
  rw [← rep]
  exact reparam_projective B q eq
    (eg sm conn compact emb dense b B rep lc lce ir det' fw fe _ deligne zero)

include H hr ordered rigidSphere in
theorem lattice_of_scheme (eg : R.Arithmetic e T hs p h y) :
    ∃ L : Submodule ℤ (invSpace (word e p).act), L.FG ∧
      Submodule.span ℂ (L : Set (invSpace (word e p).act)) = ⊤ ∧
      ∀ g, Set.BijOn (fullLinear e T hs p h y g) L L :=
  LocalSystems.Arithmetic.invariant_lattice_of_forms (full_split e T hs p h y ordered)
    (form_of_scheme e T hs H p h y hr ordered rigidSphere R eg)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
