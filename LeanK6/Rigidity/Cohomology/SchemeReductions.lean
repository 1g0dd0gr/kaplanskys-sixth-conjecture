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

public import LeanK6.Rigidity.Cohomology.Scheme
public import LeanK6.SphereIntegrality.Arithmetic.SphereLattice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Arithmetic rigidity for the scheme comparison, from the finite-field
reductions. The projective form is transported between the fundamental
groups of the two homeomorphic spaces, and the required degree-one
vanishing is transported along the canonical sheaf isomorphism.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open CategoryTheory
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open Algebraic LocalSystems.Common LocalSystems.Arithmetic
open scoped Classical

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 195000
set_option synthInstance.maxSize 7600
set_option maxRecDepth 6900
set_option linter.unusedSectionVars false

theorem reparam_irred_det {X Z V : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {I : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Atlas.Charts X (V ≃ₗ[ℂ] V) I)
    (q : Z ≃ₜ X) {o : X} {p : Z} (eq : q p = o)
    (irr : Constituent.Extension.Irreducible (Changes.algebra (B.pullback q.toContinuousMap) p))
    (det : (Set.range (Adjoint.detChar (Changes.algebra (B.pullback q.toContinuousMap) p))).Finite) :
    Constituent.Extension.Irreducible (Changes.algebra B o) ∧
      (Set.range (Adjoint.detChar (Changes.algebra B o))).Finite := by
  let e := pushHomeo q eq
  have a : (Changes.algebra (B.pullback q.toContinuousMap) p).comp e.symm.toMonoidHom =
      Changes.algebra B o := by
    rw [reparam_algebra B q eq]
    apply MonoidHom.ext
    intro g
    exact congrArg (Changes.algebra B o) (e.apply_symm_apply g)
  rw [← a]
  exact ⟨irred_precompose _ e.symm irr,det_precompose _ e.symm det⟩

theorem criterion_of_reparam {X Y Z V : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {I : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {j : C(X,Y)} {m : ℕ}
    (A : Boundary j m) (B : Atlas.Charts X (V ≃ₗ[ℂ] V) I)
    (q : Z ≃ₜ X) {o : X} {p : Z} (eq : q p = o)
    (h : Constituent.Extension.Irreducible (Changes.algebra B o) →
      (Set.range (Adjoint.detChar (Changes.algebra B o))).Finite →
      adjointFirstZero B j → ProjectiveForm (Changes.algebra B o)) :
    ExtensionCriterion (A.reparam q) p (B.pullback q.toContinuousMap) := by
  unfold ExtensionCriterion
  intro E ρ _ _ ir finite _ _ M deligne zero
  obtain ⟨irr,det⟩ := reparam_irred_det B q eq ir finite
  obtain ⟨u⟩ := (A.reparam q).deligne_iso E M deligne
  let v : directImage (B.changeGroup (endZero ℂ V)) j ≅ M :=
    changeSource (B.changeGroup (endZero ℂ V)) j q ≪≫ u.symm
  exact (reparam_projective_iff B q eq).mpr (h irr det (first_iso v zero))

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  {D : InitialCompactification p h} (R : ResolvedCompactification D)

include hr in
theorem scheme_arithmetic_of_reductions (good : SphereReductions e T hs p h y r) :
    R.Arithmetic e T hs p h y := by
  intro _ _ _ _ _ b B rep
  let q := (sphereInvariantHomeo p h).symm
  have eq : q (characterBase p h y) = sphereBase p h y :=
    (sphereInvariantHomeo p h).symm_apply_apply _
  refine criterion_of_reparam (V := ↥b.W) R.charts B q eq ?_
  intro _ _ zero
  obtain ⟨I, _⟩ := R.L.geometric_arcs R.charts R.holomorphic
  rw [rep]
  exact sphere_form e T hs p h y hr good R.charts I b B rep zero

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
