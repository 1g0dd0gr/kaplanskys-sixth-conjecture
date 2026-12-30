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
public import LeanK6.Rigidity.Boundary.CohomologicalRigidity
public import LeanK6.Rigidity.Monodromy.Model
public import LeanK6.SphereIntegrality.Arithmetic.Exhaustion
public import LeanK6.SphereIntegrality.Arithmetic.AdelicLattice
public import LeanK6.SphereIntegrality.Arithmetic.FramedIndex
public import LeanK6.SphereIntegrality.Arithmetic.FrameApplication
public import LeanK6.SphereIntegrality.Arithmetic.CohomologicalRigidity
public import LeanK6.Rigidity.Cohomology.SchemeReductions
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.ResolvedModel

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic

open Module
open scoped Matrix

variable {Γ : Type} [Group Γ] {S : Set Γ} {r : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {τ : Γ →* End ℂ V}

/-- A common number field and basis for all operators in the representation, with no
integrality condition on their entries. -/
def BettiNumberModel (ρ : Γ →* End ℂ V) : Prop :=
  let n := finrank ℂ V
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (ι : F →+* ℂ)
    (B : Γ →* Matrix (Fin n) (Fin n) F) (e : (Fin n → ℂ) ≃ₗ[ℂ] V),
    (∀ g x, ρ g (e x) = e (((B g).map ι) *ᵥ x)) ∧
    (∀ g, ι (Matrix.trace (B g)) = LinearMap.trace ℂ V (ρ g)) ∧
    Submodule.span F (Set.range B) = ⊤

/-- The finite Betti list, finite determinant, trace algebraicity and
number-field realization are all available before taking companions. -/
def BettiDescent (S : Set Γ) (r : ℕ) (ρ : Γ →* End ℂ V) : Prop :=
  Eligible S r ρ ∧ (Set.range (Adjoint.detChar ρ)).Finite ∧
    (collection S r V).Finite ∧ (∀ g, IsAlgebraic ℚ (LinearMap.trace ℂ V (ρ g))) ∧
    BettiNumberModel ρ

theorem Eligible.bettiDescent [Group.FG Γ] [NeZero r]
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)] (gen : Subgroup.closure S = H)
    (good : Eligible S r τ) : BettiDescent S r τ := by
  let : Monoid.FG Γ := Group.fg_iff_monoid_fg.mp inferInstance
  have powers (t : Γ) (ht : t ∈ S) : IsOfFinOrder (τ t) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨r, NeZero.pos r, by
      rw [← map_pow]
      exact good.power ⟨t,ht⟩⟩
  have tr := algebraic τ S good.rigid powers
  exact ⟨good, good.determinant H gen, finite_collection S r V (NeZero.pos r), tr,
    LeanK6.SphereModel.number_field_of_algebraic_traces τ good.irr tr⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open Algebraic LocalSystems.Common LocalSystems.Arithmetic Crossing
open scoped Classical

section One
variable {α V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (τ : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V)
    [Nontrivial V] {r : ℕ} [NeZero r]
    (irr : Constituent.Extension.Irreducible τ)
    (pw : ∀ t ∈ aroundSet p (framedSpherePush p h y), τ (t^r) = 1)
    (mark : ∀ i, Adjoint.adj τ (framedSpherePush p h y (FramedLifts.mark p i)) = 1)
    {S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y))}
    (sub : aroundSet p (framedSpherePush p h y) ⊆ S)
    (inside : S ⊆ Group.conjugatesOfSet (aroundSet p (framedSpherePush p h y)))
    (gen : Subgroup.closure S = Subgroup.normalClosure (aroundSet p (framedSpherePush p h y)))

include irr pw mark sub inside gen in
/-- The ordinary H¹ input on the resolved sphere gives rigidity of
deformations for every meridian test enlarged by conjugacy. -/
theorem eligible_of_sphere_vanishing
    {Y : Type} [TopologicalSpace Y] {m : ℕ}
    {j : C(SphereSpace p h,Y)} (A : Boundary j m) (I : Transverse p h A)
    (B : Atlas.Charts (SphereSpace p h) (V ≃ₗ[ℂ] V) (sphereNeighborhoods p h).Index)
    (rep : Changes.algebra B (sphereBase p h y) = τ)
    (zero : adjointFirstZero (V := V) B j) :
    Eligible S r τ := by
  let := sphereLocPath p h
  let := spherePath p h
  let := framed_index p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  have pow (t : S) : τ (t.val^r) = 1 :=
    conjugate_powers τ pw t.val (inside t.property)
  refine ⟨irr, pow, LocalSystems.rigid_of_parabolic τ S _ gen ?_ ?_⟩
  · intro t
    apply finite_image r
    intro i
    rw [MonoidHom.comp_apply, meridian_axis, ← map_pow, pow]
  let E := B.changeGroup (endZero ℂ V)
  have equiv : Changes.algebra E (sphereBase p h y) = Adjoint.adj τ :=
    (trace_adjoint _ B).trans (congrArg Adjoint.adj rep)
  rw [← equiv]
  refine LocalSystems.Edge.Based.kernel_of_derived A (sphereNeighborhoods p h) E S ?_ zero
  intro P lin loc
  have adj := lin.trans equiv
  refine transverse_lift p h y P (test_restrictions sub P loc) (NeZero.pos r) ?_ ?_ A I
  · intro t ht
    exact (DFunLike.congr_fun adj _).trans
      (adjoint_scalar τ _ 1 ((pw t ht).trans (one_smul ℂ _).symm))
  intro i
  exact (DFunLike.congr_fun adj _).trans (mark i)

end One

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)

/-- A common finite choice of meridians suitable for the Betti character
collection, independent of the irreducible constituent. -/
def SphereEligible (r : ℕ) : Prop :=
  let M := aroundSet p (framedSpherePush p h y)
  ∃ S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y)),
    S.Finite ∧ M ⊆ S ∧ S ⊆ Group.conjugatesOfSet M ∧
    Subgroup.closure S = Subgroup.normalClosure M ∧
    ∀ b : Piece e T hs p h y, Eligible S r b.act

include hr in
/-- From the group rigidity of Theorem 4.5 to the meridian conditions for integrality. -/
theorem sphere_eligible (H : Integral ℂ J) (ordered : OrderedSemisimple e T p)
    (rigid : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))) :
    SphereEligible e T hs p h y r := by
  obtain ⟨S,fin,sub,inside,gen⟩ :=
    framed_generators p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  obtain ⟨R⟩ := resolvedCompactification (initialCompactification p h)
  refine ⟨S, fin, sub, inside, gen, fun b => ?_⟩
  obtain ⟨B, rep⟩ := piece_system e T hs p h y b
  obtain ⟨_, _, _, vanish, _⟩ := piece_model_sphere e T hs H p h y b
    hr R.L R.charts R.holomorphic ordered rigid B rep
  obtain ⟨I, _⟩ := R.L.geometric_arcs R.charts R.holomorphic
  exact eligible_of_sphere_vanishing p h y b.act (Constituent.Extension.Simple.act_irred b)
    (constituent_power e T hs p h y b hr) (adjoint_frame e T hs p h y b)
    sub inside gen R.charts I B rep vanish

/-- The same finite meridians give the arithmetic Betti data for every piece. -/
def SphereBettiDescent (r : ℕ) : Prop :=
  let M := aroundSet p (framedSpherePush p h y)
  ∃ S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y)),
    S.Finite ∧ M ⊆ S ∧ S ⊆ Group.conjugatesOfSet M ∧
    Subgroup.closure S = Subgroup.normalClosure M ∧
    ∀ b : Piece e T hs p h y, BettiDescent S r b.act

theorem SphereEligible.bettiDescent (good : SphereEligible e T hs p h y r) :
    SphereBettiDescent e T hs p h y r := by
  obtain ⟨S, fin, sub, inside, gen, elig⟩ := good
  let := quotient_fg p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  let := framed_index p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  exact ⟨S, fin, sub, inside, gen, fun b => (elig b).bettiDescent _ gen⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.Statements
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace
open BuildDouble BuildDouble.OrdinaryChange
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common FourFaces LeanK6.AllWords

local notation "Q̄" => AlgebraicClosure ℚ

variable {H : Type} [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
  {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
  (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) (f : Q̄ →+* ℂ)

/-- Arithmetic descent of the irreducible constituents of §4.6 before applying the
integrality criterion. The lower bound on the colors works simultaneously for all
allowed twist exponents and all base points. -/
theorem theorem_4_5_descent :
    let : Algebra Q̄ ℂ := f.toAlgebra
    let := inputHopf (K:=ℂ) a ha
    let b := inputBasis (K:=ℂ) a
    let hb := input_fits (K:=ℂ) a ha
    let sb := input_involutive (K:=ℂ) a ha (antipode_involutive (K := Q̄) (H := H))
    let ec := specializedSplit (K:=ℂ) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ec)
    let T := Rmatrix b hb sb (splitBasis ec)
    let hs := DoubleOperations.square b hb sb (splitBasis ec)
    ∃ C : ℕ, ∀ p : List (Fin m), (∀ i, C ≤ tally p i) →
      ∀ (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) (r : ℕ) [NeZero r],
        T.curl ^ r = 1 → SphereBettiDescent ec T hs p h y r := by
  have sa := antipode_involutive (K := Q̄) (H := H)
  have : Nonempty (Fin m) := colors_nonempty a ha e
  have rigidity := LeanK6.Divisibility.theorem_4_5 a ha e f
  let : Algebra Q̄ ℂ := f.toAlgebra
  let := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  let := DoubleOperations.hopf b hb sb (splitBasis ec)
  let T := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  let : Module.Finite ℂ (Presented (matrixTable d) (read b)) := Module.Finite.of_basis (splitBasis ec)
  let : IsSemisimpleRing (Presented (matrixTable d) (read b)) := semisimple_of_involutive hs
  obtain ⟨Λ⟩ := exists_integral (K:=ℂ) (H:=Presented (matrixTable d) (read b))
  obtain ⟨C₁, van⟩ := rigidity
  refine ⟨C₁, ?_⟩
  intro p count h y r _ hr
  have ordered : OrderedSemisimple ec T p :=
    ordered_of_dual ec T hs Λ p h y hr (MulEquiv.refl _)
      (semisimple_blocks ec T hs r hr p h y)
  apply SphereEligible.bettiDescent
  exact sphere_eligible ec T hs p h y hr Λ ordered ((Cochain.rigid_iff _).mpr
    ((LeanK6.Divisibility.BoundaryRigidity.classComparison ec T hs p h y hr).toEquiv.subsingleton_congr.mpr
      (van p count r hr h y)))

end LeanK6.Statements

end
