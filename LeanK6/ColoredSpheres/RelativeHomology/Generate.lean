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

public import LeanK6.ColoredSpheres.RelativeHomology.Supported

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Reduction of the tensorial pentagon calculation to any spanning
family of homogeneous letters, not necessarily a basis. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)

section
variable {X Y ι ι' : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem span_cross (u : ι → X) (v : ι' → Y)
    (hu : Submodule.span k (Set.range u) = ⊤) (hv : Submodule.span k (Set.range v) = ⊤) :
    Submodule.span k (Set.range (fun z : ι × ι' => u z.1 ⊗ₜ[k] v z.2)) = ⊤ := by
  let W := Submodule.span k (Set.range (fun z : ι × ι' => u z.1 ⊗ₜ[k] v z.2))
  have line (i : ι) (y : Y) : u i ⊗ₜ[k] y ∈ W := by
    let f := TensorProduct.mk k X Y (u i)
    suffices (⊤ : Submodule k Y) ≤ W.comap f from this Submodule.mem_top
    rw [← hv,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span (s:=Set.range (fun z : ι × ι' => u z.1 ⊗ₜ[k] v z.2)) ⟨(i,j),rfl⟩
  apply eq_top_iff.mpr
  rw [← TensorProduct.span_tmul_eq_top,Submodule.span_le]
  rintro _ ⟨x,y,rfl⟩
  let f := (TensorProduct.mk k X Y).flip y
  suffices (⊤ : Submodule k X) ≤ W.comap f from this Submodule.mem_top
  rw [← hu,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact line i y
end

section
variable (k)
def quads (s : Set B) (z : s × s × s × s) : Payload k B 3 :=
  z.1.val ⊗ₜ[k] (z.2.1.val ⊗ₜ[k] (z.2.2.1.val ⊗ₜ[k] z.2.2.2.val))

def quints (s : Set B) (z : s × s × s × s × s) : Payload k B 4 :=
  z.1.val ⊗ₜ[k] quads k s z.2

theorem quads_full (s : Set B) (hs : Submodule.span k s = ⊤) :
    Submodule.span k (Set.range (quads k s)) = ⊤ := by
  let f := fun x : s => x.val
  have hf : Submodule.span k (Set.range f) = ⊤ := by simpa only [f,Subtype.range_coe] using hs
  let g : s × s → B ⊗[k] B := fun x => f x.1 ⊗ₜ[k] f x.2
  let t : s × s × s → B ⊗[k] (B ⊗[k] B) := fun x => f x.1 ⊗ₜ[k] g x.2
  have hg : Submodule.span k (Set.range g) = ⊤ := span_cross f f hf hf
  have ht : Submodule.span k (Set.range t) = ⊤ := span_cross f g hf hg
  have hv := span_cross f t hf ht
  exact hv

theorem quints_full (s : Set B) (hs : Submodule.span k s = ⊤) :
    Submodule.span k (Set.range (quints k s)) = ⊤ := by
  have hv := span_cross (fun x : s => x.val) (quads k s)
    (by simpa only [Subtype.range_coe] using hs) (quads_full k s hs)
  exact hv
end

end LeanK6.PeriodMaps.Unpack

