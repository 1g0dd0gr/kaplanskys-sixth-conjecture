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

public import LeanK6.ColoredSpheres.GradedAlgebras.Grading
public import LeanK6.ColoredSpheres.InvariantHomology.Finite

@[expose] public section
noncomputable section
namespace Divisibility.InvariantHomology

open Module LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.Statements
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {B : Type*} [Ring B] [Algebra k B] {ρ : J →ₐ[k] End k B}

theorem invariant_coordinates (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (R : Type*) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r, algebraMap R B r ∈ invSpace ρ)
    (hall : ∀ x ∈ invSpace ρ, ∃ r : R, algebraMap R B r = x)
    (ft : Algebra.FiniteType k (invariants ρ hm hu)) (fin : Module.Finite (invariants ρ hm hu) B) :
    Algebra.FiniteType k R ∧ Module.Finite R B := by
  let S := invariants ρ hm hu
  let f : R →ₐ[k] S := (IsScalarTower.toAlgHom k R B).codRestrict S hinv
  have eq : Function.Bijective f := by
    constructor
    · intro r s h
      exact hinj (congrArg Subtype.val h)
    · intro s
      obtain ⟨r,hr⟩ := hall s.val s.property
      exact ⟨r,Subtype.ext hr⟩
  let e : R ≃ₐ[k] S := AlgEquiv.ofBijective f eq
  refine ⟨ft.equiv e.symm, ?_⟩
  obtain ⟨⟨s,hs⟩⟩ := fin
  refine ⟨s,eq_top_iff.mpr ?_⟩
  intro x hx'
  clear hx'
  have hx : x ∈ Submodule.span S (s : Set B) := by rw [hs]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r y _ h =>
    obtain ⟨t,rfl⟩ := e.surjective r
    exact (congrArg (· ∈ Submodule.span R (s : Set B)) (Algebra.smul_def t y)).mp
      (Submodule.smul_mem _ t h)

variable [CharZero k] [IsAlgClosed k] [IsSemisimpleRing J] [Module.Finite k J]
    {I : Type*} [Fintype I] [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

theorem apply_total_grading
    (R : Type*) [CommRing R] [Algebra k R] [Algebra R (DiskAlg C T)] [IsScalarTower k R (DiskAlg C T)]
    (hinj : Function.Injective (algebraMap R (DiskAlg C T)))
    (hinv : ∀ r, algebraMap R (DiskAlg C T) r ∈ invSpace (diskAct C T))
    (hall : ∀ x ∈ invSpace (diskAct C T), ∃ r : R, algebraMap R (DiskAlg C T) r = x) :
    Algebra.FiniteType k R ∧ Module.Finite R (DiskAlg C T) := by
  obtain ⟨⟨gr⟩,_,_,stable,fg,gen⟩ := disk_grading C T
  have hm := disk_compat C T
  have hu : Channel.UnitAction (diskAct C T) := diskAct_one C T
  obtain ⟨_,ft,fin⟩ := proposition_3_3_graded (diskAct C T) hm hu T (disk_braided C T)
    (totalPart C T) stable fg gen
  exact invariant_coordinates hm hu R hinj hinv hall ft fin

end Divisibility.InvariantHomology
end
