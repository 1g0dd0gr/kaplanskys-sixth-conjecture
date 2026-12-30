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

public import LeanK6.ColoredSpheres.BarComplex.Disk
public import LeanK6.ColoredSpheres.RibbonOperators.CrossWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The disk space as the simultaneous quotient of all colored tensor words -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

open DirectSum
variable {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "α" => fun p => Label.act (wordOf C p)

def movesAt (p q : List I) : Set (U p ≃ₗ[k] U q) := {f | Walk C T f}

abbrev freely := ⨁ p : List I, (wordOf C p).X
abbrev diskRelations : Submodule k (freely C) := Disk.relations (movesAt C T)
def DiskAlg := freely C ⧸ diskRelations C T

instance diskAdd : AddCommGroup (DiskAlg C T) := inferInstanceAs (AddCommGroup (freely C ⧸ diskRelations C T))
instance diskMod : Module k (DiskAlg C T) := inferInstanceAs (Module k (freely C ⧸ diskRelations C T))

def single (p : List I) : U p →ₗ[k] DiskAlg C T :=
  Disk.wordMap (movesAt C T) p

theorem single_move {p q : List I} {f : U p ≃ₗ[k] U q} (hf : Walk C T f) (x : U p) :
    single C T q (f x) = single C T p x :=
  Disk.move (movesAt C T) (.edge hf) x

theorem single_change {p q : List I} (h : p=q) (x : U p) :
    single C T q (changeOf C h x) = single C T p x := by
  subst q; rfl

@[elab_as_elim]
theorem disk_ind {P : DiskAlg C T → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (of : ∀ p x, P (single C T p x))
    (z : DiskAlg C T) : P z := by
  change freely C ⧸ diskRelations C T at z
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    change P ((diskRelations C T).mkQ z)
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero]; exact zero
    | of p x => exact of p x
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy

variable {M : Type*} [AddCommGroup M] [Module k M]

theorem disk_ext {f g : DiskAlg C T →ₗ[k] M}
    (h : ∀ p x, f (single C T p x) = g (single C T p x)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using disk_ind C T with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | of p x => exact h p x

def descends (F : ∀ p : List I, U p →ₗ[k] M) : Prop :=
  ∀ ⦃p q⦄ (f : U p ≃ₗ[k] U q), Walk C T f → ∀ x, F q (f x) = F p x

def diskLift (F : ∀ p : List I, U p →ₗ[k] M) (h : descends C T F) :
    DiskAlg C T →ₗ[k] M :=
  (diskRelations C T).liftQ (DirectSum.toModule k (List I) M F) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,f,hf,x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,DirectSum.toModule_lof,
      DirectSum.toModule_lof,h f hf,sub_self])

theorem diskLift_single (F : ∀ p : List I, U p →ₗ[k] M) (h : descends C T F)
    (p : List I) (x : U p) : diskLift C T F h (single C T p x) = F p x :=
  DirectSum.toModule_lof k (φ:=F) p x

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


