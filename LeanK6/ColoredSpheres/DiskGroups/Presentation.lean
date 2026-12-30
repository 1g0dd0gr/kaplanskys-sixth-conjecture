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

public import LeanK6.ColoredSpheres.DiskGroups.Presented

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8200
set_option maxRecDepth 5300

namespace Divisibility.InvariantHomology.DiskModel
open Module Coalgebra HopfAlgebra TensorProduct DirectSum
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open scoped TensorProduct

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)

def onFree : Free C →ₐ[k] DiskAlg C T :=
  TensorAlgebra.lift k (DirectSum.toModule k I (DiskAlg C T) (atom C T))

theorem onFree_letter (i : I) (x : (C i).X) :
    onFree C T (letterMap C i x) = atom C T i x := by
  rw [onFree,letterMap,LinearMap.comp_apply,TensorAlgebra.lift_ι_apply]
  exact DirectSum.toModule_lof k (φ := atom C T) i x

theorem onFree_zero (x : Q C ⊗[k] Q C) : onFree C T (relation C T x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul x y =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x z hx hz => rw [add_tmul,map_add,map_add,hx,hz,add_zero]
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y z hy hz => rw [tmul_add,map_add,map_add,hy,hz,add_zero]
      | of j y =>
        change onFree C T (relation C T (inc C i x ⊗ₜ[k] inc C j y)) = 0
        rw [relation_inc,map_sub,map_mul,map_sum,sub_eq_zero]
        simp only [map_mul,onFree_letter]
        exact quadratic_atom C T i j x y

theorem ideal_le : ideal C T ≤ TwoSidedIdeal.ker (onFree C T) := by
  refine TwoSidedIdeal.span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  exact (TwoSidedIdeal.mem_ker _).mpr (onFree_zero C T x)

def toDisk : Presented C T →ₐ[k] DiskAlg C T :=
  (ideal C T).ringCon.liftₐ (onFree C T)
    (TwoSidedIdeal.ringCon_le_iff.mp (ideal_le C T))

theorem toDisk_project (x : Free C) :
    toDisk C T (project C T x) = onFree C T x := rfl

theorem toDisk_generator (i : I) (x : (C i).X) :
    toDisk C T (generator C T i x) = atom C T i x := onFree_letter C T i x

def fromDisk : DiskAlg C T →ₐ[k] Presented C T :=
  extend C T _ (quadratic_generator C T)

theorem fromDisk_atom (i : I) (x : (C i).X) :
    fromDisk C T (atom C T i x) = generator C T i x :=
  extend_atom C T _ (quadratic_generator C T) i x

theorem onFree_inverse : (fromDisk C T).comp (onFree C T) = project C T := by
  apply TensorAlgebra.hom_ext
  apply Q_ext
  intro i x
  change fromDisk C T (onFree C T (letterMap C i x)) = generator C T i x
  rw [onFree_letter,fromDisk_atom]

def presentation [Fintype I] : Presented C T ≃ₐ[k] DiskAlg C T :=
  AlgEquiv.ofAlgHom (toDisk C T) (fromDisk C T)
    (atom_ext C T _ _ fun i x => by
      rw [AlgHom.comp_apply,fromDisk_atom,toDisk_generator]; rfl)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨x,rfl⟩ := project_surjective C T x
      exact DFunLike.congr_fun (onFree_inverse C T) x)

theorem presentation_generator [Fintype I] (i : I) (x : (C i).X) :
    presentation C T (generator C T i x) = atom C T i x := toDisk_generator C T i x

theorem generated [Fintype I] : Algebra.adjoin k (atoms C T : Set (DiskAlg C T)) = ⊤ := by
  let R := Algebra.adjoin k (atoms C T : Set (DiskAlg C T))
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨z,rfl⟩ := (presentation C T).surjective x
  obtain ⟨z,rfl⟩ := project_surjective C T z
  induction z using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes,AlgEquiv.commutes]
    exact R.algebraMap_mem r
  | ι z =>
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero,map_zero,map_zero]; exact R.zero_mem
    | add x y hx hy => rw [map_add,map_add,map_add]; exact R.add_mem hx hy
    | of i x =>
      change presentation C T (generator C T i x) ∈ R
      rw [presentation_generator]
      exact Algebra.subset_adjoin (atom_mem C T i x)
  | add x y hx hy => rw [map_add,map_add]; exact R.add_mem hx hy
  | mul x y hx hy => rw [map_mul,map_mul]; exact R.mul_mem hx hy

end Divisibility.InvariantHomology.DiskModel
end
