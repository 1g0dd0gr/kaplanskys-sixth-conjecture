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

public import LeanK6.ColoredSpheres.RelativeHomology.Selectors
public import LeanK6.ColoredSpheres.RelativeHomology.SyncBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.ColoredSpheres.Bar FourFaces Unpack
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3600
universe u v w
variable {k : Type u} {J : Type v} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} [DecidableEq I] [Fintype I] (C : I → Label k J)
  (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
local notation "B" => DiskAlg C T

def letters (t : I → k) : Module.End k B := (scale C T t).toLinearMap
def words (m : ℕ) (t : I → k) : Module.End k (Payload k B m) := applyAll (scale C T t) m
def chains (m : ℕ) (t : I → k) : Module.End k (Chains k B (m+1)) := synchronized (scale C T t) m

theorem spanned_letters : Spanned (letters C T) := by
  apply eq_top_iff.mpr
  intro x hx
  clear hx
  induction x using disk_ind C T with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | of p x => exact Submodule.subset_span ⟨tally p,fun t => scale_single C T t p x⟩

theorem spanned_words (m : ℕ) : Spanned (words C T m) := by
  induction m with
  | zero => exact spanned_letters C T
  | succ m ih =>
    apply eq_top_iff.mpr
    intro z hz
    clear hz
    change B ⊗[k] Payload k B m at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul u z =>
      induction z using Spanned.induction _ ih with
      | h0 => rw [tmul_zero]; exact Submodule.zero_mem _
      | hadd x y hx hy => rw [tmul_add]; exact Submodule.add_mem _ hx hy
      | hsmul c x hx => rw [tmul_smul]; exact Submodule.smul_mem _ c hx
      | he β x hx =>
        induction u using disk_ind C T with
        | zero => rw [zero_tmul]; exact Submodule.zero_mem _
        | add u v hu hv => rw [add_tmul]; exact Submodule.add_mem _ hu hv
        | of p y =>
          refine Submodule.subset_span ⟨tally p + β,?_⟩
          intro t
          change applyAll (scale C T t) (m+1) (single C T p y ⊗ₜ[k] x) = _
          have e : applyAll (scale C T t) m x = RibbonOperators.weight t β • x := hx t
          rw [applyAll_step,scale_single,e,smul_tmul_smul,weight_add]

theorem spanned_chains (m : ℕ) : Spanned (chains C T m) := by
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  obtain ⟨x,rfl⟩ := (pack k B m).surjective z
  induction x using Spanned.induction _ (spanned_words C T (m+1)) with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | he β x hx =>
    refine Submodule.subset_span ⟨β,?_⟩
    intro t
    change synchronized (scale C T t) m (pack k B m x) = _
    have e : applyAll (scale C T t) (m+1) x = RibbonOperators.weight t β • x := hx t
    rw [synchronized_pack,e,map_smul]

theorem take_boundary (α : I → ℕ) (m : ℕ) (z : Chains k B (m+2)) :
    tens k B (differential k B (m+2)) (take (chains C T (m+1)) α z) =
      take (chains C T m) α (tens k B (differential k B (m+2)) z) :=
  Spanned.natural (chains C T (m+1)) α (spanned_chains C T (m+1)) (chains C T m)
    (tens k B (differential k B (m+2)))
    (fun t x => synchronized_boundary (scale C T t) m x) z

theorem take_fixed (α : I → ℕ) (x : B) (hx : x ∈ invSpace (diskAct C T)) :
    take (letters C T) α x ∈ invSpace (diskAct C T) := by
  intro g
  have e := Spanned.natural _ α (spanned_letters C T) (letters C T) (diskAct C T g)
    (fun t z => (scale_equiv C T t g z).symm) x
  rw [e,hx g,map_smul]

end LeanK6.PeriodMaps.Selection

