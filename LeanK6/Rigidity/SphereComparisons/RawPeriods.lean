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

public import LeanK6.Rigidity.SphereComparisons.Uniform
public import LeanK6.Algebra.Double.Semisimple
public import LeanK6.Rigidity.PeriodMaps.OrderedPrimitives

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7000

/-! §§4.1–4.5. The input consists of the ordered boundary restrictions
and canonical data on the unrestricted simultaneous presentation.
The uniform rigidity bound is independent of the exponent. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace FourFaces Canonical
open ColoredDisk ColoredDisk.FramedLifts
open scoped TensorProduct

variable {k : Type} {J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))

local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "χ" => diskAct C 𝓣

/-- The return path acts by the same dual Artin action on the raw
sphere. In particular no scalar correction occurs when changing the
order of markings. -/
def braidPeriodLaw
    (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (z : Period k _ (Module.Dual k (invSpace (doubleWord e p).act)))
    (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)) :
    Family.BraidRelations C 𝓣 p z where
  push := (collapse p r (framedSpherePush p h y)).comp
    ((framedSpherePush p h y).comp (FramedLifts.braid p))
  read := by
    intro g
    rw [hz]
    let a := (collapse p r (framedSpherePush p h y)).comp
      ((framedSpherePush p h y).comp (FramedLifts.braid p))
    change (doubleSphereRoot e T hs p h y hr (a g)⁻¹).dualMap =
      (artinOf C 𝓣 p g⁻¹).dualMap
    rw [← map_inv, MonoidHom.comp_apply, MonoidHom.comp_apply,
      doubleSphereRoot_mk, doubleSphere_push,
      doubleFramed, MonoidHom.comp_apply, forget_braid]

def OrderedPeriodPrimitives : Prop :=
  ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1),
      ∀ (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
      5 ≤ p.length →
      ∀ z : Period k _ (Module.Dual k (invSpace (doubleWord e p).act)),
        ∀ hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr),
          Nonempty (OrderedPrimitives C 𝓣 p r p.length (orderedRoot p h y r) z
            (braidPeriodLaw e T hs r hr p h y z hz)
            (Crossing.prod_involutive hs) (diagonal_curl e T hs))

theorem raw_intervals (geom : OrderedPeriodPrimitives e T hs) :
    AllIntervals e T hs := by
  intro r _ hr
  haveI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have hs₂ := Crossing.prod_involutive hs
  letI : IsSemisimpleRing (J ⊗[k] J) := LeanK6.TraceBounds.semisimple_of_involutive hs₂
  obtain ⟨μ⟩ := exists_integral (K:=k) (H:=J ⊗[k] J)
  refine ⟨μ, ?_⟩
  intro p h y hp z hz
  obtain ⟨o⟩ := geom r hr p h y hp z hz
  have ht := disk_curl C 𝓣 hs₂ (diagonal_curl e T hs)
  exact OrderedPrimitives.intervals C 𝓣 p μ hs₂ ht o

theorem raw_rigidity [Nonempty (Fin n)] [IsAlgClosed k]
    (ht : Function.Surjective (T.doubled hs).drinfeld)
    (geom : OrderedPeriodPrimitives e T hs) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (Adjoint.dualAction
          (doubleSphereRoot e T hs p h y hr))) :=
  uniform_rigidity e T hs ht (raw_intervals e T hs geom)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
