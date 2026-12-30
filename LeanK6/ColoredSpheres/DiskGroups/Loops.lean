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

public import LeanK6.ColoredSpheres.RibbonOperators.Loops
public import LeanK6.ColoredSpheres.RibbonOperators.Generator
public import LeanK6.ColoredSpheres.RelativeHomology.Spanned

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

open DiskBraids LeanK6.PeriodMaps.FourFaces LeanK6.PeriodMaps.Selection

def differences (p : List I) : Submodule k (U p) :=
  Submodule.span k {z | ∃ (g : colored p) (x : U p), (artinLoopsOf C T p g).val x - x = z}

omit [DecidableEq I] in
theorem constant_loop {p : List I} {f : U p ≃ₗ[k] U p} (hf : Walk C T f) (x : U p) :
    (differences C T p).mkQ (f x) = (differences C T p).mkQ x := by
  obtain ⟨g,hg⟩ := artinLoops_surj C T p ⟨f,hf⟩
  apply (Submodule.Quotient.eq _).mpr
  exact Submodule.subset_span ⟨g,x,by rw [hg]⟩

omit [DecidableEq I] in
theorem transport_eq {p q : List I} {f g : U q ≃ₗ[k] U p}
    (hf : Walk C T f) (hg : Walk C T g) (x : U q) :
    (differences C T p).mkQ (f x) = (differences C T p).mkQ (g x) := by
  have e := constant_loop C T (hg.inv.cat hf) (g x)
  rwa [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at e

def reduce (p q : List I) : U q →ₗ[k] U p ⧸ differences C T p := by
  classical
  exact if h : q.Perm p then
    (differences C T p).mkQ.comp (walk_of_perm C T h).choose.toLinearMap else 0

theorem reduce_apply {p q : List I} {f : U q ≃ₗ[k] U p} (h : Walk C T f) (x : U q) :
    reduce C T p q x = (differences C T p).mkQ (f x) := by
  rw [reduce,dite_eq_left h.perm]
  exact transport_eq C T (walk_of_perm C T h.perm).choose_spec h x

theorem reduce_descends (p : List I) : descends C T (reduce C T p) := by
  intro q r f hf x
  by_cases h : r.Perm p
  · obtain ⟨g,hg⟩ := walk_of_perm C T h
    rw [reduce_apply C T hg,reduce_apply C T (hf.cat hg)]
    rfl
  · have h' : ¬ q.Perm p := fun e => h (hf.perm.symm.trans e)
    rw [reduce,dite_eq_right h,reduce,dite_eq_right h',LinearMap.zero_apply,LinearMap.zero_apply]

def retract (p : List I) : DiskAlg C T →ₗ[k] U p ⧸ differences C T p :=
  diskLift C T _ (reduce_descends C T p)

theorem retract_single (p : List I) (x : U p) :
    retract C T p (single C T p x) = (differences C T p).mkQ x := by
  rw [retract,diskLift_single,reduce_apply C T (Walk.refl p)]
  rfl

theorem single_kernel (p : List I) :
    LinearMap.ker (single C T p) = differences C T p := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (differences C T p).mkQ x = 0
    rw [← retract_single,LinearMap.mem_ker.mp hx,map_zero]
  · rintro _ ⟨g,x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,single_move C T
      (loop_walk C T (artinLoopsOf C T p g)),sub_self]

end Divisibility.InvariantHomology.DiskModel
end
