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

public import LeanK6.Rigidity.PeripheralLoops.Infinity
public import LeanK6.Rigidity.PeriodMaps.Four

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical



namespace Plane
open Paths

def free : FreeGroup Bool ≃* Loops where
  __ := FreeGroup.lift circuit
  invFun := representation (steps FreeGroup.of) center
  left_inv x := by
    have e : (representation (steps (FreeGroup.of (α:=Bool))) center).comp
        (FreeGroup.lift circuit) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro b
      rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,read_circuit]
      rfl
    exact DFunLike.congr_fun e x
  right_inv x := by
    have e : (FreeGroup.lift circuit).comp (representation (steps FreeGroup.of) center) =
        MonoidHom.id _ := by
      apply MonoidHom.eq_of_eqOn_dense peripheral_generate
      rintro _ ⟨b,rfl⟩
      rw [MonoidHom.comp_apply,read_circuit,FreeGroup.lift_apply_of]
      rfl
    exact DFunLike.congr_fun e x

theorem free_of (b : Bool) : free (FreeGroup.of b) = circuit b :=
  FreeGroup.lift_apply_of

def powers (r : ℕ) : Set Loops := {circuit false ^ r,circuit true ^ r,outer ^ r}

def relations (r : ℕ) := Subgroup.normalClosure (powers r)

instance (r : ℕ) : (relations r).Normal := inferInstanceAs (Subgroup.normalClosure _).Normal

theorem inverse_relation {G : Type*} [Group G] (a b c : G) :
    Subgroup.normalClosure ({a,b,c} : Set G) = Subgroup.normalClosure ({a,b,c⁻¹} : Set G) := by
  apply le_antisymm <;> apply Subgroup.normalClosure_le_normal
  · rintro _ (rfl|rfl|e)
    · exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
    · exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [Set.mem_singleton_iff] at e
    rw [e]
    apply (Subgroup.inv_mem_iff (H := Subgroup.normalClosure ({a,b,c⁻¹} : Set G))).mp
    exact Subgroup.subset_normalClosure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rintro _ (rfl|rfl|e)
  · exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
  · exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [Set.mem_singleton_iff] at e
  rw [e]
  apply Subgroup.inv_mem
  exact Subgroup.subset_normalClosure
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem descended (r : ℕ) :
    (Subgroup.normalClosure (Four.relations r)).map free.toMonoidHom = relations r := by
  rw [Subgroup.map_normalClosure _ free.toMonoidHom free.surjective,relations]
  simp only [Four.relations,Set.image_insert_eq,Set.image_singleton,map_pow,map_mul,
    MulEquiv.coe_toMonoidHom,free_of,powers,outer_eq,inv_pow]
  exact inverse_relation _ _ _

def triangle (r : ℕ) : Four.Triangle r ≃* (Loops ⧸ relations r) :=
  QuotientGroup.congr _ _ free (descended r)

theorem triangle_of (r : ℕ) (b : Bool) :
    triangle r (PresentedGroup.of b) = QuotientGroup.mk' (relations r) (circuit b) :=
  congrArg (QuotientGroup.mk' (relations r)) (free_of b)

theorem infinity (r : ℕ) : outer ^ r ∈ relations r :=
  Subgroup.subset_normalClosure
    (s:=powers r) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
