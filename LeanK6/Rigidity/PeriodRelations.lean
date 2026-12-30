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

public import LeanK6.Rigidity.Boundary.Period

@[expose] public section

/-!
# Lemma 4.3 and Proposition 4.4
-/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

namespace LeanK6.Statements.Boundary
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.TraceBounds.AntipodeTrace
open DiskBraids DiskBraids.Cable Harmonic Unpack
open scoped unitInterval TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} (M : TwistedSpheres h r) (sem : Semisimple (u.T.comp D.disk))

section Period
variable [Fintype ι] {M} (K : RealChambers M) (μ : Integral ℂ J)

variable [Module.Finite ℂ J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)

include sem hs hC in
/-- **Lemma 4.3.** Let ω̄ be the form of Lemma 4.2 for t = 4. Its integral ξ along the
associativity interval, which runs from `K.chamber 0`, with partition ab | ce, to
`K.chamber 1`, with partition bc | ea, is a functional on the Hochschild chains
e ⊗ a ⊗ b ⊗ c of B, where ξ(a,b,c;e) = ξ(e ⊗ a ⊗ b ⊗ c). It satisfies
ξ(b,c,d;a) = -ξ(a,b,c;d), and ξ ∘ b₄ = 0, i.e. the identity (4.3). By `Descent.haar` and
`Descent.other` it is extended by the Haar projection and is zero on all other total
multidegrees and whenever a slot has degree zero. -/
theorem lemma_4_3 {w : M.X 3 → M.X 3 → Dual ℂ (Payload ℂ (DiskAlg C T) 3)}
    (hw : Descent D M (by omega) μ w) :
    let ξ : Dual ℂ (Payload ℂ (DiskAlg C T) 3) := w (K.chamber 1) (K.chamber 0)
    (∀ a b c d : DiskAlg C T, ξ (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) =
      -ξ (d ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)))) ∧
    ξ.comp (b₄ ℂ (DiskAlg C T)) = 0 ∧
    ∀ a b c d e : DiskAlg C T,
      ξ ((e*a) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) - ξ (e ⊗ₜ[ℂ] ((a*b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) +
        ξ (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] ((b*c) ⊗ₜ[ℂ] d))) - ξ (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c*d)))) +
        ξ ((d*e) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) = 0 :=
  LeanK6.Divisibility.BoundaryRigidity.lemma_4_3 D sem K μ hs hC hw (LeanK6.Divisibility.BoundaryRigidity.ChamberLift.standard K)

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] LeanK6.GroundField.SplitAlg ℂ d)
  (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R (DiskAlg C T)]
  [IsScalarTower ℂ R (DiskAlg C T)]
  (hR : ∀ a : R, algebraMap R (DiskAlg C T) a ∈ invSpace (diskAct C T))

include sem K μ hs hC e hR in
/-- **Proposition 4.4.** Let R be the algebra of invariants of B and suppose that the content α
of p satisfies (3.2): each Hochschild 3-cycle of B of multidegree α is a sum of a boundary and
a chain in B ⊗ R^{⊗3}. For every splitting of α into four nonempty contents, given by the lists
i, and every choice c of complementary disks, the restriction of ω to the varying
four-pointed sphere vanishes identically. -/
theorem proposition_4_4
    (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (c : Arrival C T p 3 i)
    (x y : M.X 3) : restrictedForm D M (by omega) c hi x y = 0 :=
  LeanK6.Divisibility.BoundaryRigidity.proposition_4_4 D sem K μ hs hC e R hR high i hi c x y (LeanK6.Divisibility.BoundaryRigidity.ChamberLift.standard K)

end Period

section Paper
open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField LeanK6.PeriodMaps.Spheres
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

/-- **Proposition 4.4** for the classes of the paper and the stacks X_t = `spheres r`:
if all the multiplicities of α are at least N, then for every class with coefficients in
W_α^*, every splitting of α into four nonempty contents and every choice of complementary
disks, the restriction to the varying four-pointed sphere vanishes identically. -/
theorem proposition_4_4_paper (ht : Function.Surjective (T.doubled hs).drinfeld) :
    ∃ N : ℕ, ∀ p : List (Fin n), (∀ i, N ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
        (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
        (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))
        (i : (pieces (diagonal e) (T.doubled hs) 3).index)
        (hi : hits (diagonal e) (T.doubled hs) 3 (tally p) i)
        (c : Arrival (diagonal e) (T.doubled hs) p 3 i) (x y' : (spheres (r := r)).X 3),
        restrictedForm (diskPeriodLaw e T hs r hr p h y z hz) (spheres (r := r)) (by omega) c hi x y' = 0 := by
  obtain ⟨N,hN⟩ := LeanK6.Divisibility.RootForms.proposition_4_4_paper e T hs ht
  refine ⟨N,fun p hp r _ hr h y z hz i hi c x y' => ?_⟩
  have := fiber_finite (C:=diagonal e) (T:=T.doubled hs) (p:=p) 3 hi
  have sem := paper_semisimple e T hs r hr p h y z hz
  have zero := (LeanK6.Divisibility.RootForms.four_zero_iff _ sem i hi c).mp
    ((LeanK6.Divisibility.RootForms.four_zero_differential _ sem i hi c).mpr
      (hN p hp r hr h y z hz i hi c))
  rw [restrictedForm,zero,map_zero]
  rfl

end Paper
end LeanK6.Statements.Boundary
