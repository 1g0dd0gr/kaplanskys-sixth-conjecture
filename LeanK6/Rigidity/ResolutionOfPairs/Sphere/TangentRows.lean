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

public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.AnalyticCoordinates
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.LinearSystem

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
open LeanK6.ProjectiveChart Topology Algebraic
open scoped Classical
variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
  {D : InitialCompactification p h} (L : LinearSystem p h D)

theorem affine_pivot_criterion (z : L.Space) (k : L.Index) (hk : z.val k k ≠ 0) :
    z ∈ Set.range L.includeX ↔ z.val (none,k.2) k / z.val k k ≠ 0 := by
  have a := partialTraceLeft_pivot_nonzero (affineLift D.eval) L.values z.property hk
  have read : partialTraceLeft (Option (Fin D.n)) (Fin L.rank) z.val none k.1 /
      partialTraceLeft (Option (Fin D.n)) (Fin L.rank) z.val k.1 k.1 =
        z.val (none,k.2) k / z.val k k :=
    partialTraceLeft_pivot_ratio (affineLift D.eval) L.values z.property hk none
  change ((L.over z).val k.1 k.1 ≠ 0) at a
  change (L.over z).val none k.1 / (L.over z).val k.1 k.1 = _ at read
  rw [L.proper_model.2.2.2.2,←read]
  change (L.over z).val none none ≠ 0 ↔ _
  rw [div_ne_zero_iff, and_iff_left a]
  exact (closure_pivot_nonzero_iff (affineLift D.eval) (L.over z).property none k.1 a).symm

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
open LeanK6.ProjectiveChart Topology Algebraic Filter
open scoped Classical BigOperators
variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
  {D : InitialCompactification p h} (L : LinearSystem p h D)

def pivotVec (k : L.Index) (z : L.Space) : L.Index → ℂ :=
  fun i => z.val i k / z.val k k

/-- A completed polynomial system. Its final rows complete the divisor
parameters to a full invertible Jacobian at the central point. -/
structure AlgebraicPatch (m : ℕ) (y : L.Space) where
  pivot : L.Index
  pivot_ne : y.val pivot pivot ≠ 0
  equations : ℕ
  count : ℕ
  pos : 0 < count
  bound : count ≤ m
  U : Set (L.Index → ℂ)
  openU : IsOpen U
  atU : L.pivotVec pivot y ∈ U
  eqn : Fin equations → MvPolynomial L.Index ℂ
  normal : Fin count → MvPolynomial L.Index ℂ
  tangent : Fin (m-count) → MvPolynomial L.Index ℂ
  center_eqn : ∀i, MvPolynomial.eval (L.pivotVec pivot y) (eqn i)=0
  center_normal : ∀i, MvPolynomial.eval (L.pivotVec pivot y) (normal i)=0
  center_tangent : ∀i, MvPolynomial.eval (L.pivotVec pivot y) (tangent i)=0
  exact_locus : ∀x∈U, (∀i, MvPolynomial.eval x (eqn i)=0) ↔
    ∃ z:L.Space, z.val pivot pivot ≠ 0 ∧ L.pivotVec pivot z=x
  unit : (L.Index→ℂ) → ℂ
  order : Fin count → ℕ
  order_pos : ∀i,0<order i
  divisor : ∀x∈U, (∀i, MvPolynomial.eval x (eqn i)=0) →
    unit x ≠ 0 ∧
      x (none,pivot.2)=unit x * ∏i,(MvPolynomial.eval x (normal i))^(order i)
  jacobian : (L.Index→ℂ) ≃L[ℂ]
    ((Fin equations→ℂ) × ((Fin count→ℂ) × (Fin (m-count)→ℂ)))
  jac_eqn : ∀v i, (jacobian v).1 i =
    ∑j, v j * MvPolynomial.eval (L.pivotVec pivot y) (MvPolynomial.pderiv j (eqn i))
  jac_normal : ∀v i, (jacobian v).2.1 i =
    ∑j, v j * MvPolynomial.eval (L.pivotVec pivot y) (MvPolynomial.pderiv j (normal i))
  jac_tangent : ∀v i, (jacobian v).2.2 i =
    ∑j, v j * MvPolynomial.eval (L.pivotVec pivot y) (MvPolynomial.pderiv j (tangent i))

def PolynomialSNC : Prop :=
  ∃ m:ℕ,∀ b:↥((Set.range L.includeX)ᶜ), Nonempty (L.AlgebraicPatch m b.val)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
end

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem

open LeanK6.ProjectiveChart MvPolynomial Algebraic
open scoped Classical BigOperators

/-- A pointwise test for the interior of a polynomial chart suffices to construct its
algebraic SNC patch. The divisor condition requires a nonzero scalar at each point. -/
theorem algebraicPatch_of_interior {K : Type*} {p : List K} {h : 3 ≤ p.length}
    {D : InitialCompactification p h} (L : LinearSystem p h D) {m : ℕ} {y : L.Space}
    (boundary : y ∉ Set.range L.includeX)
    (pivot : L.Index) (pivot_ne : y.val pivot pivot ≠ 0)
    (r c : ℕ) (bound : c ≤ m)
    (U : Set (L.Index → ℂ)) (openU : IsOpen U) (atU : L.pivotVec pivot y ∈ U)
    (eqn : Fin r → MvPolynomial L.Index ℂ)
    (normal : Fin c → MvPolynomial L.Index ℂ)
    (tangent : Fin (m-c) → MvPolynomial L.Index ℂ)
    (center_normal : ∀ i, eval (L.pivotVec pivot y) (normal i) = 0)
    (center_tangent : ∀ i, eval (L.pivotVec pivot y) (tangent i) = 0)
    (locus : ∀ x ∈ U, (∀ i, eval x (eqn i) = 0) ↔
      ∃ z : L.Space, z.val pivot pivot ≠ 0 ∧ L.pivotVec pivot z = x)
    (interior : ∀ x ∈ U, (∀ i, eval x (eqn i) = 0) →
      (x (none,pivot.2) ≠ 0 ↔ ∀ i, eval x (normal i) ≠ 0))
    (jacobian : (L.Index → ℂ) ≃L[ℂ] ((Fin r → ℂ) × ((Fin c → ℂ) × (Fin (m-c) → ℂ))))
    (jac_eqn : ∀ v i, (jacobian v).1 i =
      ∑ j, v j * eval (L.pivotVec pivot y) (pderiv j (eqn i)))
    (jac_normal : ∀ v i, (jacobian v).2.1 i =
      ∑ j, v j * eval (L.pivotVec pivot y) (pderiv j (normal i)))
    (jac_tangent : ∀ v i, (jacobian v).2.2 i =
      ∑ j, v j * eval (L.pivotVec pivot y) (pderiv j (tangent i))) :
    Nonempty (L.AlgebraicPatch m y) := by
  have center_eqn : ∀ i, eval (L.pivotVec pivot y) (eqn i) = 0 :=
    (locus _ atU).mpr ⟨y,pivot_ne,rfl⟩
  have pos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro cz
    have all : ∀ i : Fin c, eval (L.pivotVec pivot y) (normal i) ≠ 0 := by
      intro i
      have ilt := i.isLt
      omega
    exact boundary ((L.affine_pivot_criterion y pivot pivot_ne).mpr
      ((interior _ atU center_eqn).mpr all))
  let prod (x : L.Index → ℂ) := ∏ i, eval x (normal i)
  let scalar (x : L.Index → ℂ) := if prod x = 0 then 1 else x (none,pivot.2) / prod x
  refine ⟨{
    pivot := pivot
    pivot_ne := pivot_ne
    equations := r
    count := c
    pos := pos
    bound := bound
    U := U
    openU := openU
    atU := atU
    eqn := eqn
    normal := normal
    tangent := tangent
    center_eqn := center_eqn
    center_normal := center_normal
    center_tangent := center_tangent
    exact_locus := locus
    unit := scalar
    order := fun _ => 1
    order_pos := fun _ => Nat.zero_lt_one
    divisor := ?_
    jacobian := jacobian
    jac_eqn := jac_eqn
    jac_normal := jac_normal
    jac_tangent := jac_tangent }⟩
  intro x hx heqn
  have factors : prod x ≠ 0 ↔ ∀ i, eval x (normal i) ≠ 0 := by
    constructor
    · intro p i hi
      exact p (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · intro z
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => z i)
  have nz := (interior x hx heqn).trans factors.symm
  simp only [pow_one]
  change scalar x ≠ 0 ∧ x (none,pivot.2) = scalar x * prod x
  by_cases hz : prod x = 0
  · have root : x (none,pivot.2) = 0 :=
      not_not.mp (fun h => (nz.mp h) hz)
    rw [show scalar x = 1 from ite_eq_left hz, hz, mul_zero]
    exact ⟨one_ne_zero,root⟩
  · have root := nz.mpr hz
    rw [show scalar x = x (none,pivot.2) / prod x from ite_eq_right hz]
    exact ⟨div_ne_zero root hz, (div_mul_cancel₀ _ hz).symm⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem

open LeanK6.ProjectiveChart MvPolynomial Algebraic
open LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 265000 in
/-- A bijective row differential gives the continuous Jacobian for the algebraic SNC
patch. -/
theorem algebraicPatch_of_bijective_rows {K : Type*} {p : List K} {h : 3 ≤ p.length}
    {D : InitialCompactification p h} (L : LinearSystem p h D) {m : ℕ} {y : L.Space}
    (boundary : y ∉ Set.range L.includeX)
    (pivot : L.Index) (pivot_ne : y.val pivot pivot ≠ 0)
    (r c : ℕ) (bound : c ≤ m)
    (U : Set (L.Index → ℂ)) (openU : IsOpen U) (atU : L.pivotVec pivot y ∈ U)
    (eqn : Fin r → MvPolynomial L.Index ℂ)
    (normal : Fin c → MvPolynomial L.Index ℂ)
    (tangent : Fin (m-c) → MvPolynomial L.Index ℂ)
    (center_normal : ∀ i, eval (L.pivotVec pivot y) (normal i) = 0)
    (center_tangent : ∀ i, eval (L.pivotVec pivot y) (tangent i) = 0)
    (locus : ∀ x ∈ U, (∀ i, eval x (eqn i) = 0) ↔
      ∃ z : L.Space, z.val pivot pivot ≠ 0 ∧ L.pivotVec pivot z = x)
    (interior : ∀ x ∈ U, (∀ i, eval x (eqn i) = 0) →
      (x (none,pivot.2) ≠ 0 ↔ ∀ i, eval x (normal i) ≠ 0))
    (bij : Function.Bijective
      (rowDifferential (L.pivotVec pivot y) (Sum.elim eqn (Sum.elim normal tangent)))) :
    Nonempty (L.AlgebraicPatch m y) := by
  obtain ⟨jac,eq,normalEq,tangentEq⟩ :=
    continuousJacobian_of_rowDifferential (L.pivotVec pivot y) eqn normal tangent bij
  exact algebraicPatch_of_interior L boundary pivot pivot_ne r c bound U openU atU eqn normal tangent
    center_normal center_tangent locus interior jac eq normalEq tangentEq

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem

open LeanK6.ProjectiveChart LeanK6.SphereResolution MvPolynomial Set
open LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
open ColoredDisk.FramedLifts Algebraic

variable {α : Type*} {p : List α} {h : 3 ≤ p.length} {D : InitialCompactification p h}

theorem algebraicPatch_of_transverse (L:LinearSystem p h D) {m:ℕ} {y:L.Space}
    (boundary:y∉Set.range L.includeX)
    (pivot:L.Index) (pivot_ne:y.val pivot pivot≠0)
    (r c:ℕ) (bound:c≤m) (card:Fintype.card L.Index=r+m)
    (U:Set (L.Index→ℂ)) (openU:IsOpen U) (atU:L.pivotVec pivot y∈U)
    (eqn:Fin r→MvPolynomial L.Index ℂ) (normal:Fin c→MvPolynomial L.Index ℂ)
    (zero:∀i,eval (L.pivotVec pivot y) (normal i)=0)
    (locus:∀x∈U,(∀i,eval x (eqn i)=0) ↔
      ∃z:L.Space,z.val pivot pivot≠0 ∧ L.pivotVec pivot z=x)
    (interior:∀x∈U,(∀i,eval x (eqn i)=0) →
      (x (none,pivot.2)≠0 ↔ ∀i,eval x (normal i)≠0))
    (onto:Function.Surjective (rowDifferential (L.pivotVec pivot y) (Sum.elim eqn normal))) :
    Nonempty (L.AlgebraicPatch m y) := by
  obtain ⟨T,center,bij⟩ := supplement_polynomial_rows (L.pivotVec pivot y) r c m bound card eqn normal onto
  exact L.algebraicPatch_of_bijective_rows boundary pivot pivot_ne r c bound U openU atU
    eqn normal T zero center locus interior bij

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
end
