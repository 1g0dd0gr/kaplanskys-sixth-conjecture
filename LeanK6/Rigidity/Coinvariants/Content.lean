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

public import LeanK6.Rigidity.DiskPeriods.Split

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

def part (β : ι → ℕ) : Submodule ℂ (DiskAlg C T) :=
  ⨆ (p : List ι) (_ : tally p = β), LinearMap.range (single C T p)

theorem part_eq (p : List ι) : part C T (tally p) = LinearMap.range (single C T p) := by
  refine le_antisymm (iSup_le fun q => iSup_le fun h => ?_)
    (le_iSup_of_le p (le_iSup_of_le rfl le_rfl))
  obtain ⟨f,hf⟩ := walk_of_perm C T (tally_perm.mp h)
  rintro _ ⟨x,rfl⟩
  exact ⟨f x,single_move C T hf x⟩

theorem part_finite (p : List ι) : Module.Finite ℂ (part C T (tally p)) := by
  rw [part_eq]
  exact Module.Finite.range _

theorem stable (p : List ι) (g : J) (x : DiskAlg C T) (h : x ∈ part C T (tally p)) :
    diskAct C T g x ∈ part C T (tally p) := by
  rw [part_eq] at h ⊢
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,(diskAct_single C T g p x).symm⟩

def action (b : ι → ℕ)
    (v : ∀ (g : J) (x : DiskAlg C T), x ∈ part C T b → diskAct C T g x ∈ part C T b) :
    J →ₐ[ℂ] End ℂ (part C T b) where
  toFun g := (diskAct C T g).restrict (v g)
  map_zero' := LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => DFunLike.coe f x.val) (map_zero (diskAct C T)))
  map_one' := LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => DFunLike.coe f x.val) (map_one (diskAct C T)))
  map_add' g h := LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => DFunLike.coe f x.val) (map_add (diskAct C T) g h))
  map_mul' g h := LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => DFunLike.coe f x.val) (map_mul (diskAct C T) g h))
  commutes' c := LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => DFunLike.coe f x.val) ((diskAct C T).commutes c))

def component (b : ι → ℕ) (u : Module.Finite ℂ (part C T b))
    (v : ∀ (g : J) (x : DiskAlg C T), x ∈ part C T b → diskAct C T g x ∈ part C T b) :
    Label ℂ J where
  X := part C T b
  finite := u
  act := action C T b v

def homogeneous (p : List ι) : Label ℂ J :=
  component C T (tally p) (part_finite C T p) (stable C T p)

def pass (p : List ι) : (wordOf C p).X →ₗ[ℂ] (homogeneous C T p).X :=
  (single C T p).codRestrict (part C T (tally p)) (fun x => by rw [part_eq]; exact ⟨x,rfl⟩)

theorem onto (p : List ι) : Function.Surjective (pass C T p) := by
  rintro ⟨x,h⟩
  rw [part_eq] at h
  obtain ⟨x,rfl⟩ := h
  exact ⟨x,rfl⟩

theorem linear (p : List ι) :
    Equivariant (wordOf C p).act (homogeneous C T p).act (pass C T p) :=
  fun g x => Subtype.ext ((diskAct_single C T g p x).symm)

end LeanK6.Divisibility.Coinvariants
end
