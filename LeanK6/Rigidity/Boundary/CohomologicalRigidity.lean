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

public import LeanK6.Rigidity.SphereRepresentations
public import LeanK6.Rigidity.Boundary.Tangent
public import LeanK6.Rigidity.Boundary.Period
public import LeanK6.Rigidity.BoundaryForms.Rigidity
public import LeanK6.Rigidity.AnnularTwists.Quotient
public import LeanK6.Rigidity.CutMonodromy.Cochains

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace
open BuildDouble BuildDouble.OrdinaryChange
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common FourFaces LeanK6.AllWords
open LeanK6.Statements.Boundary
open LeanK6.PeriodMaps.Spheres
open ColoredDisk ColoredDisk.FramedLifts

namespace BoundaryRigidity

section
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length)) {r : ℕ} (hr : T.curl ^ r = 1)

abbrev classDual :
    FramedMotion.RootClasses p r →*
      Module.End ℂ (Module.Dual ℂ (invSpace (Label.act (doubleWord e p)))) :=
  (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)).comp
    (FramedMotion.rootIdentify p h y r).symm.toMonoidHom

def classComparison :
    Cochain.H1 (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)) ≃ₗ[ℂ]
      Cochain.H1 (classDual e T hs p h y hr) :=
  Cochain.changeGroup _ (FramedMotion.rootIdentify p h y r)

end

/-- Theorem 4.5. The first cohomology of the group with the r-th
power relations vanishes for all sufficiently large multiplicities.
The threshold is independent of the integral, r and the basepoint. -/
def SphereRigidity {J : Type} [Ring J] [HopfAlgebra ℂ J]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J))) : Prop :=
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (classDual e T hs p h y hr))

export LeanK6.Divisibility.RootForms (rigidity_of_four_points uniform)

end BoundaryRigidity

local notation "Q̄" => AlgebraicClosure ℚ

/-
The arithmetic criterion applies to the complex doubles obtained
from the algebraic closure of the rationals at the base point whose
SL component is 1.
-/
abbrev Question :=
  ∀ {J : Type} [Ring J] [HopfAlgebra ℂ J] {m : ℕ} {c : Fin m → ℕ}
    [∀ i, NeZero (c i)], (J ≃ₐ[ℂ] SplitAlg ℂ c) → Crossing ℂ J →
    Function.Involutive (HopfAlgebra.antipode ℂ (A := J)) → Prop

def OnDoubles (Q : Question) : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
    (n : ℕ) (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
    (m : ℕ) (c : Fin m → ℕ) [∀ i, NeZero (c i)]
    (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) (f : Q̄ →+* ℂ),
    let : Algebra Q̄ ℂ := f.toAlgebra
    let := inputHopf (K:=ℂ) a ha
    let b := inputBasis (K:=ℂ) a
    let hb := input_fits (K:=ℂ) a ha
    let sb := input_involutive (K:=ℂ) a ha (antipode_involutive (K := Q̄) (H := H))
    let ec := specializedSplit (K:=ℂ) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ec)
    Q ec (Rmatrix b hb sb (splitBasis ec)) (DoubleOperations.square b hb sb (splitBasis ec))

theorem OnDoubles.imp {P Q : Question} (h : OnDoubles P)
    (step : ∀ {J : Type} [Ring J] [HopfAlgebra ℂ J] {m : ℕ} {c : Fin m → ℕ}
      [∀ i, NeZero (c i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ c) (T : Crossing ℂ J)
      (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J))),
      P e T hs → Q e T hs) : OnDoubles Q := by
  intro H _ _ _ _ n d _ a ha m c _ e f _ _ _ _ _ _ _
  exact step _ _ _ (h H n d a ha m c e f)

namespace Argument

/-- Proposition 3.5, expressed on the doubled disk algebra. -/
theorem cycles : OnDoubles BoundaryRigidity.CoveredCycles := by
  intro H _ _ _ _ n d _ a ha m c _ e f
  let sa := antipode_involutive (K := Q̄) (H := H)
  let : Algebra Q̄ ℂ := f.toAlgebra
  let := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  let := DoubleOperations.hopf b hb sb (splitBasis ec)
  exact _root_.Divisibility.InvariantHomology.disk_high ec (Rmatrix b hb sb (splitBasis ec))
    (DoubleOperations.square b hb sb (splitBasis ec)) (doubled_surj b hb sb (splitBasis ec))

/-- §3 → Proposition 4.4. -/
theorem periods (h : OnDoubles BoundaryRigidity.CoveredCycles) :
    OnDoubles RootForms.CurveFourPointVanishing :=
  h.imp (fun _ _ _ => RootForms.curve_four_point_of_cycles _ _ _)

/-- Proposition 4.4 → Theorem 4.5. -/
theorem rigidity (h : OnDoubles RootForms.CurveFourPointVanishing) :
    OnDoubles BoundaryRigidity.SphereRigidity := by
  intro H _ _ _ _ n d _ a ha m c _ e f _ _ b hb sb ec _
  let : Nonempty (Fin m) := Statements.colors_nonempty a ha e
  let T := Rmatrix b hb sb (splitBasis ec)
  let hs := DoubleOperations.square b hb sb (splitBasis ec)
  obtain ⟨C,van⟩ := RootForms.rigidity_of_root_four_points ec T hs
    (RootForms.from_curves ec T hs (h H n d a ha m c e f))
  refine ⟨C,?_⟩
  intro p count r _ hr hp y
  exact (BoundaryRigidity.classComparison ec T hs p hp y hr).toEquiv.subsingleton_congr.mp
    (van p count r hr hp y)

end Argument

variable {H : Type} [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
  {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
  (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) (f : Q̄ →+* ℂ)
/-- **Theorem 4.5.** There exists a constant C depending only on M such that
H¹(Γ_α[r], W_α*) = 0 whenever α_i ≥ C for all i. Here r is any positive integer
such that the r-th powers of all twists of M are trivial. -/
theorem theorem_4_5 :
    letI : Algebra Q̄ ℂ := f.toAlgebra
    letI := inputHopf (K:=ℂ) a ha
    let b := inputBasis (K:=ℂ) a
    let hb := input_fits (K:=ℂ) a ha
    let sb := input_involutive (K:=ℂ) a ha (antipode_involutive (K := Q̄) (H := H))
    let ec := specializedSplit (K:=ℂ) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ec)
    let T := Rmatrix b hb sb (splitBasis ec)
    let hs := DoubleOperations.square b hb sb (splitBasis ec)
    ∃ C : ℕ, ∀ p : List (Fin m), (∀ i, C ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r]
        (hr : T.curl ^ r = 1) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (BoundaryRigidity.classDual ec T hs p h y hr)) := by
  exact Argument.rigidity (Argument.periods Argument.cycles) H n d a ha m c e f

end LeanK6.Divisibility
end
