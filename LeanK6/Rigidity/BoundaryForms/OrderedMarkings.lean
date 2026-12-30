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

public import LeanK6.Rigidity.BoundaryForms.Tree
public import LeanK6.Rigidity.OrderedConfigurations.Classes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

variable (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
    (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))
    {m : ℕ} (hm : 2 ≤ m)
    (i : (pieces (diagonal e) (T.doubled hs) m).index)
    (hi : hits (diagonal e) (T.doubled hs) m (tally p) i)
    (c : Arrival (diagonal e) (T.doubled hs) p m i)
local notation "D" => diskPeriodLaw e T hs r hr p h y z hz
local notation "ρ" => Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)

theorem marked_injective (b : Disk p.length) :
    Function.Injective (orderedPull (by omega : 2 ≤ p.length-1) ρ (marking p h y r b)) := by
  intro a a' q
  apply sub_eq_zero.mp
  rw [← Ordered.marking_zero p h y r b ρ,map_sub,q,sub_self]

theorem paper_marking : orderedMark D c = marking p h y r c.braid := rfl

theorem paper_rep : orderedRep D c = (ρ).comp (marking p h y r c.braid) :=
  congrArg (fun τ => MonoidHom.comp τ (marking p h y r c.braid)) hz

theorem paper_path (x x' : Labelled (p.length-1) r)
    (b : rootPoint x.proj ⟶ rootPoint x'.proj) (v : (orderedSystem D hm hi c).fiber (rootPoint x'.proj)) :
    read (arity hm hi) (orderedRep D c) x ((orderedSystem D hm hi c).T b v) =
      (ρ) (marking p h y r c.braid (root_paths (arity hm hi) x x' b))
        (read (arity hm hi) (orderedRep D c) x' v) := by
  refine (read_T (arity hm hi) (orderedRep D c) x x' b v).trans ?_
  exact congrArg (fun τ => DFunLike.coe (τ (root_paths (arity hm hi) x x' b))
    (read (arity hm hi) (orderedRep D c) x' v)) (paper_rep e T hs r hr p h y z hz i c)

theorem paper_class : orderedClass D hm hi c =
    orderedPull (arity hm hi) z.T (marking p h y r c.braid) (cls z) := rfl

theorem paper_lemma_4_2 :
    ∃! A : Block D hm hi, Equivariant hm A.coefficients A.form ∧
      Differentiates hm A.coefficients A.integral A.form ∧
      ∀ (b : Arrival (diagonal e) (T.doubled hs) p m i) (F : Central hm hi r),
        (∀ x v, F.pullValue (orderedSystem D hm hi b)
          (baseField (arity hm hi) (orderedSystem D hm hi b) (orderedClass D hm hi b)) x v =
          (A.dual b F).app (rootPoint x) (A.form x v)) ∧
        ∀ w : Form hm A.coefficients, (∀ x v, F.pullValue (orderedSystem D hm hi b)
          (baseField (arity hm hi) (orderedSystem D hm hi b) (orderedClass D hm hi b)) x v =
          (A.dual b F).app (rootPoint x) (w x v)) → w = A.form := by
  have : Module.Finite ℂ J := Module.Finite.of_basis (splitBasis e)
  have hs₂ := Crossing.prod_involutive hs
  have : IsSemisimpleRing (J ⊗[ℂ] J) := LeanK6.TraceBounds.semisimple_of_involutive hs₂
  obtain ⟨μ⟩ := exists_integral (K:=ℂ) (H:=J ⊗[ℂ] J)
  exact geometric_lemma_4_2 D (paper_semisimple e T hs r hr p h y z hz)
    hm hi μ hs₂ (diagonal_curl e T hs)


end LeanK6.Divisibility.RootForms
end
