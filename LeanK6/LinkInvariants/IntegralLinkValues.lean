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

public import LeanK6.LinkInvariants.Pure
public import LeanK6.LinkInvariants.Links
public import LeanK6.LinkInvariants.ObjectColors.Integral

@[expose] public section

/-!
# Values of closed braids from Proposition 4.6 (§5, proof of Lemma 5.1)

The action of a pure braid on Hom(i,W) is, after bending, the action on the sphere
Hom(1, W i*) fixing the additional marking, so its eigenvalues are units by
Proposition 4.6. A power of a braid preserving W is pure, hence the eigenvalues of the
braid on each multiplicity space are integral, and the value of the closure is Σ dᵢ
tr(β | Hom(i,W)) up to a root of unity.
-/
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
open BuildDouble BuildDouble.OrdinaryChange LeanK6.IntegralTensors
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common Padding LeanK6.AllWords LeanK6.Ribbon LeanK6.TracePairing
open LeanK6.IntegralTensors.RegularMeridian.BraidClosure LeanK6.Exhaust LeanK6.IntegralTensors.Orbit

local notation "Q̄" => AlgebraicClosure ℚ

open ColoredDisk ColoredDisk.FramedLifts LeanK6.Statements
section Closed
variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (f : Q̄ →+* ℂ) (p : ℕ) [Fact p.Prime]
  {J₀ Jc Jp : Type} [Ring J₀] [Ring Jc] [Ring Jp]
  [HopfAlgebra Q̄ J₀] [HopfAlgebra ℂ Jc] [HopfAlgebra (PadicAlgCl p) Jp]
  (e₀ : J₀ ≃ₐ[Q̄] SplitAlg Q̄ d) (T₀ : Crossing Q̄ J₀)
  (ec : Jc ≃ₐ[ℂ] SplitAlg ℂ d) (Tc : Crossing ℂ Jc)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=Jc)))
  (units : PureOnLong ec Tc)
  (e : Jp ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d) (T : Crossing (PadicAlgCl p) Jp)
  (Dc : WordChange f e₀ ec T₀ Tc) (Dp : WordChange (localEmbedding p) e₀ e T₀ T)

include hs units Dc Dp in
theorem closed_braids : ClosedBraids.BraidValueIntegral p e T := by
  intro w g θ r hr hθ
  let b := fun i : Fin n => finBasis Q̄ (intertwinerSpace e₀ i (word e₀ w).act)
  let B := fun i => LinearMap.toMatrix (b i) (b i) (postcompositionAction e₀ T₀ i w g)
  choose bc hc using fun i => Dc.post_baseChange w i (b i)
  choose bp hp using fun i => Dp.post_baseChange w i (b i)
  -- some power of the braid is pure
  obtain ⟨l,hl,pure⟩ := exists_positive_pure_power w g
  obtain ⟨t,ht,hm⟩ := framing_value (localEmbedding p) θ r hr hθ
  have spec : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ y : ℂ,
      (((B i).map f) ^ m).charpoly.IsRoot y → IsIntegral ℤ y := by
    intro i
    refine ⟨l,hl,fun y hy => ?_⟩
    rw [show (B i).map f = _ from hc i g,LinearMap.toMatrix_pow,← map_pow,
      LinearMap.charpoly_toMatrix] at hy
    exact (pure_multiplicity ec Tc hs units i w (g ^ l) pure y
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hy)).2.1
  have h := weighted_trace_nonnegative f p (localEmbedding p) B d spec hr ht
  rw [hm] at h
  change AtLeast (finiteValue p) 0 (θ * LinearMap.trace (PadicAlgCl p) _
    (artinLoops e T w g).val.toLinearMap)
  rw [loop_trace]
  refine (congrArg (fun z => AtLeast (finiteValue p) 0 (θ * z))
    (Finset.sum_congr rfl fun i _ => ?_)).mp h
  rw [show (B i).map (localEmbedding p) = _ from hp i g,← LinearMap.trace_eq_matrix_trace _ (bp i)]

end Closed

variable {H : Type} [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
  {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
  (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c)

/-- Passage from pure braids on words of length at least three to the framed marked
sphere. -/
theorem pure_long (f : Q̄ →+* ℂ) (input : OnDoubles UnitSpectrum) :
    letI : Algebra Q̄ ℂ := f.toAlgebra
    letI := inputHopf (K:=ℂ) a ha
    let b := inputBasis (K:=ℂ) a
    let hb := input_fits (K:=ℂ) a ha
    let sb := input_involutive (K:=ℂ) a ha (antipode_involutive (K := Q̄) (H := H))
    let ec := specializedSplit (K:=ℂ) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ec)
    PureOnLong ec (Rmatrix b hb sb (splitBasis ec)) := by
  have key := input H n d a ha m c e f
  let : Algebra Q̄ ℂ := f.toAlgebra
  let := inputHopf (K:=ℂ) a ha
  let b := inputBasis (K:=ℂ) a
  let hb := input_fits (K:=ℂ) a ha
  let sb := input_involutive (K:=ℂ) a ha (antipode_involutive (K := Q̄) (H := H))
  let ec := specializedSplit (K:=ℂ) a ha e
  let := DoubleOperations.hopf b hb sb (splitBasis ec)
  intro _ _ _ _ w hw g
  have h := key w hw 1 (FramedMotion.vectorIdentify w hw 1
    (framedSpherePush w hw 1 (braid w (Subgroup.inclusion (ordered_le w) g))))
  rw [mapping_identify, full_read, framedAction_braid] at h
  exact h

/-- Closed braids colored by simple objects of K have integral values. -/
theorem closed_values_of_spectrum (p : ℕ) [Fact p.Prime] (input : OnDoubles UnitSpectrum) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    ClosedBraids.BraidValueIntegral p ep (Rmatrix b hb sb (splitBasis ep)) := by
  let f : Q̄ →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Q̄) (M := ℂ)).toRingHom
  have sa := antipode_involutive (K := Q̄) (H := H)
  have units := pure_long a ha e f input
  let : Algebra Q̄ ℂ := f.toAlgebra
  let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
  let := inputHopf (K:=ℂ) a ha
  let := inputHopf (K:=PadicAlgCl p) a ha
  let u := inputBasis (K:=ℂ) a
  let hu := input_fits (K:=ℂ) a ha
  let su := input_involutive (K:=ℂ) a ha sa
  let b := inputBasis (K:=PadicAlgCl p) a
  let hb := input_fits (K:=PadicAlgCl p) a ha
  let sb := input_involutive (K:=PadicAlgCl p) a ha sa
  let ec := specializedSplit (K:=ℂ) a ha e
  let ep := specializedSplit (K:=PadicAlgCl p) a ha e
  let := DoubleOperations.hopf a ha sa (splitBasis e)
  let := DoubleOperations.hopf u hu su (splitBasis ec)
  let := DoubleOperations.hopf b hb sb (splitBasis ep)
  exact closed_braids f p e (Rmatrix a ha sa (splitBasis e))
    ec (Rmatrix u hu su (splitBasis ec)) (DoubleOperations.square u hu su (splitBasis ec)) units
    ep (Rmatrix b hb sb (splitBasis ep))
    (specialize (K:=ℂ) a ha sa e) (specialize (K:=PadicAlgCl p) a ha sa e)

set_option maxHeartbeats 6000000 in
theorem sphere_links_of_spectrum (p : ℕ) [Fact p.Prime] (input : OnDoubles UnitSpectrum) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} {N : C → ℕ} (P : ∀ c, Presented (matrixTable d) (read b) →ₐ[PadicAlgCl p]
        Matrix (Fin (N c)) (Fin (N c)) (PadicAlgCl p)),
      ClosedBraids.IntegralOnSphere ep Tp hs P := by
  have values := closed_values_of_spectrum a ha e p input
  intro _ _ b hb sb ep _ Tp hs C N P
  exact ClosedBraids.sphere_integral hs P values

set_option maxHeartbeats 6000000 in
theorem objects_of_spectrum (p : ℕ) [Fact p.Prime] (input : OnDoubles UnitSpectrum) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} (U : C → RibbonOperators.Label (PadicAlgCl p) (Presented (matrixTable d) (read b))),
      ObjectColors.Integral ep Tp hs U := by
  intro _ _ b hb sb ep _ Tp hs C U
  exact ObjectColors.of_coordinates hs U (ObjectColors.standard U)
    (sphere_links_of_spectrum a ha e p input (ObjectColors.standard U).coefficients)

set_option maxHeartbeats 6000000 in
/-- **Lemma 5.1.** For every oriented framed link L in the ribbon diagram calculus for S³ whose components are colored by
arbitrary objects of K = Rep D(H), given by matrices P c, the unnormalized ribbon value
satisfies ν⟨L⟩ ≥ 0, and ⟨∅⟩ = 1. -/
theorem links_of_spectrum (p : ℕ) [Fact p.Prime] (input : OnDoubles UnitSpectrum) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} {N : C → ℕ} (P : ∀ c, Presented (matrixTable d) (read b) →ₐ[PadicAlgCl p]
        Matrix (Fin (N c)) (Fin (N c)) (PadicAlgCl p)),
      (∀ L : Links.FramedLink C, 0 ≤ localValue p (L.value P Tp hs ep)) ∧
      (Links.FramedLink.none C).value P Tp hs ep = 1 := by
  have values := closed_values_of_spectrum a ha e p input
  intro _ _ b hb sb ep _ Tp hs C N P
  exact ClosedBraids.value_integral hs P values

/-- Lemma 5.1 for every prime and every split table. The value of the empty
link and the allowed arbitrary module labels are part of the conclusion. -/
def IntegralLinks : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
    (n : ℕ) (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
    (m : ℕ) (c : Fin m → ℕ) [∀ i, NeZero (c i)]
    (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) (p : ℕ) [Fact p.Prime],
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} (U : C → RibbonOperators.Label (PadicAlgCl p) (Presented (matrixTable d) (read b))),
      ObjectColors.Integral ep Tp hs U

/-- Proposition 4.6 gives the eigenvalue condition used in Lemma 5.1. -/
theorem Argument.links (units : OnDoubles UnitSpectrum) : IntegralLinks := by
  intro H _ _ _ _ n d _ a ha m c _ e p _
  exact objects_of_spectrum a ha e p units

/- Corollaries for a single table, starting with the arithmetic criterion. -/
theorem closed_values (p : ℕ) [Fact p.Prime] (input : OnDoubles OnSphere) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    BraidIntegral p ep (Rmatrix b hb sb (splitBasis ep)) := by
  intro _ _ b hb sb ep _
  exact (closed_values_of_spectrum a ha e p
    (@proposition_4_6 input)).moves

theorem lemma_5_1_objects (p : ℕ) [Fact p.Prime] (input : OnDoubles OnSphere) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} (U : C → RibbonOperators.Label (PadicAlgCl p) (Presented (matrixTable d) (read b))),
      ObjectColors.Integral ep Tp hs U :=
  objects_of_spectrum a ha e p
    (@proposition_4_6 input)

theorem lemma_5_1_sphere (p : ℕ) [Fact p.Prime] (input : OnDoubles OnSphere) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} {N : C → ℕ} (P : ∀ c, Presented (matrixTable d) (read b) →ₐ[PadicAlgCl p]
        Matrix (Fin (N c)) (Fin (N c)) (PadicAlgCl p)),
      ClosedBraids.IntegralOnSphere ep Tp hs P :=
  sphere_links_of_spectrum a ha e p
    (@proposition_4_6 input)

theorem lemma_5_1 (p : ℕ) [Fact p.Prime] (input : OnDoubles OnSphere) :
    let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    let := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    let := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} {N : C → ℕ} (P : ∀ c, Presented (matrixTable d) (read b) →ₐ[PadicAlgCl p]
        Matrix (Fin (N c)) (Fin (N c)) (PadicAlgCl p)),
      (∀ L : Links.FramedLink C, 0 ≤ localValue p (L.value P Tp hs ep)) ∧
      (Links.FramedLink.none C).value P Tp hs ep = 1 :=
  links_of_spectrum a ha e p
    (@proposition_4_6 input)

end LeanK6.Divisibility
