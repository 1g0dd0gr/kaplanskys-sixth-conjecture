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

public import LeanK6.ColoredSpheres.BarComplex.Localized
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The residue fiber at a central point -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Stalk
universe u v w
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] (m : Ideal R)

theorem point [IsAlgClosed k] [Algebra.FiniteType k R] [m.IsMaximal] :
    ∃ r : R →ₐ[k] k, ∀ x, r x = 0 ↔ x ∈ m := by
  letI := Ideal.Quotient.field m
  haveI : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let f : R ⧸ m →ₐ[k] k := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ k m), fun x => ?_⟩
  rw [AlgHom.comp_apply,← map_zero f,show ∀ y, f y = f 0 ↔ y=0 from fun y => f.injective.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

variable (B) in
def vert : Ideal B where
  carrier := (m • (⊤ : Submodule R B) : Submodule R B)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := by
    intro b x hx
    change b*x ∈ m • (⊤ : Submodule R B)
    change x ∈ m • (⊤ : Submodule R B) at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _; rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz; rw [mul_add]; exact Submodule.add_mem _ hy hz

instance : (vert B m).IsTwoSided where
  mul_mem_of_left := by
    intro x b hx
    change x*b ∈ m • (⊤ : Submodule R B)
    change x ∈ m • (⊤ : Submodule R B) at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _; rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz; rw [add_mul]; exact Submodule.add_mem _ hy hz

variable (k B) in
def residue : B →ₐ[k] B ⧸ vert B m := Ideal.Quotient.mkₐ k _

theorem residue_zero (x : B) : residue k B m x = 0 ↔ x ∈ m • (⊤ : Submodule R B) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem residue_onto : Function.Surjective (residue k B m) := Ideal.Quotient.mkₐ_surjective k _

variable (r : R →ₐ[k] k) (hr : ∀ x, r x = 0 ↔ x ∈ m)

include hr in
theorem residue_smul (a : R) (x : B) :
    residue k B m (a • x) = r a • residue k B m x := by
  have ha : a - algebraMap k R (r a) ∈ m := (hr _).mp (by rw [map_sub,r.commutes]; exact sub_self _)
  have hh := (residue_zero (k:=k) m ((a - algebraMap k R (r a)) • x)).mpr
    (Submodule.smul_mem_smul ha Submodule.mem_top)
  rwa [sub_smul,IsScalarTower.algebraMap_smul R,map_sub,map_smul _ (r a),sub_eq_zero] at hh

end Stalk
end LeanK6.ColoredSpheres.Braid


